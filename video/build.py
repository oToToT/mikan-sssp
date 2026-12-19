"""Render every chapter and join them, with the narration, into video/3b1b.mkv.

    tools/video/env/bin/python video/build.py              # 1080p60, 2 renders at once
    tools/video/env/bin/python video/build.py -q l         # a quick 480p15 cut
    tools/video/env/bin/python video/build.py --join-only  # reuse the rendered chapters
    tools/video/env/bin/python video/build.py -q l 01 02   # only some chapters

The voice is --voice, else $MIKAN_VOICE, else "narrator"; it must have been
joined (narrate.py join). Each voice renders into its own tools/video/media/<voice>/,
and a chapter is rendered again only when its scene, common.py, narration.py or
its timing changed. The file gets one video track (the chapters appended), the
narration (leveled, AAC), soft English subtitles from the script and a marker
per chapter.

At most SLOTS renders run at once, whoever starts them (preview.py too): a render
waits for a free slot, so builds and previews side by side do not crowd memory.
"""

import argparse
import contextlib
import fcntl
import hashlib
import json
import os
import subprocess
import sys
import time
import wave
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

sys.dont_write_bytecode = True
sys.path.insert(0, str(Path(__file__).resolve().parent))

from narration import ROOT, TOOLS, VOICES, chapter_name, chapters, lead_of, timing, voice_name  # noqa: E402

BIN = TOOLS / "env" / "bin"
OUT = TOOLS / "out"
RES = {"l": "480p15", "m": "720p30", "h": "1080p60", "k": "2160p60"}
SLOTS = 2
TITLE = "Mikan: shortest paths with negative weights"


def env(**extra) -> dict:
    """Manim and ffmpeg with HOME, TMPDIR and caches inside tools/video."""
    e = dict(os.environ, HOME=str(TOOLS / "home"), TMPDIR=str(TOOLS / "tmp"), PYTHONDONTWRITEBYTECODE="1", **extra)
    e["PATH"] = f"{BIN}:{e['PATH']}"
    return e


@contextlib.contextmanager
def slot():
    """Hold one of SLOTS lock files for the length of a render."""
    (TOOLS / "tmp").mkdir(parents=True, exist_ok=True)
    waited = False
    while True:
        for i in range(SLOTS):
            f = open(TOOLS / "tmp" / f"render-slot-{i}.lock", "w")
            try:
                fcntl.flock(f, fcntl.LOCK_EX | fcntl.LOCK_NB)
            except BlockingIOError:
                f.close()
                continue
            try:
                yield
            finally:
                fcntl.flock(f, fcntl.LOCK_UN)
                f.close()
            return
        if not waited:
            print("waiting for a free render slot", file=sys.stderr, flush=True)
            waited = True
        time.sleep(2)


def movie(ch: str, q: str, voice: str) -> Path:
    return TOOLS / "media" / voice / "videos" / f"ch{ch}" / RES[q] / f"Ch{ch}.mp4"


def inputs(ch: str, voice: str) -> str:
    """A hash of everything a chapter's frames depend on."""
    h = hashlib.sha256()
    for f in ("common.py", "narration.py", f"ch{ch}.py", f"script/{next((ROOT / 'video' / 'script').glob(f'{ch}-*.txt')).name}"):
        h.update((ROOT / "video" / f).read_bytes())
    h.update(json.dumps(timing(ch, voice)).encode())
    return h.hexdigest()


def render(ch: str, q: str, voice: str, force: bool = False) -> tuple[Path, list[str]]:
    """The chapter's movie, and what the render said about drift and timing."""
    out, stamp = movie(ch, q, voice), inputs(ch, voice)
    done = out.with_suffix(".inputs")
    if not force and out.exists() and done.exists() and done.read_text() == stamp:
        return out, ["up to date"]
    with slot():
        r = subprocess.run(
            [BIN / "manim", "render", f"-q{q}", "-v", "WARNING", "--media_dir", TOOLS / "media" / voice, ROOT / "video" / f"ch{ch}.py", f"Ch{ch}"],
            env=env(MIKAN_VOICE=voice), capture_output=True, text=True,
        )
    if r.returncode:
        raise SystemExit(f"ch{ch} failed:\n{r.stdout[-2000:]}\n{r.stderr[-3000:]}")
    done.write_text(stamp)
    return out, ["rendered"] + [ln for ln in r.stderr.splitlines() if ln.startswith(("drift", "note"))]


def duration(p: Path) -> float:
    r = subprocess.run([BIN / "ffprobe", "-v", "error", "-show_entries", "format=duration", "-of", "csv=p=0", p], capture_output=True, text=True, check=True)
    return float(r.stdout)


def srt_time(t: float) -> str:
    ms = round(t * 1000)
    return f"{ms // 3600000:02d}:{ms // 60000 % 60:02d}:{ms // 1000 % 60:02d},{ms % 1000:03d}"


def pieces(text: str, width: int = 84) -> list[str]:
    """A long sentence as subtitle events of at most two lines of ~42 characters."""
    out, cur = [], ""
    for w in text.split():
        if cur and len(cur) + 1 + len(w) > width:
            out.append(cur)
            cur = w
        else:
            cur = f"{cur} {w}".strip()
    out.append(cur)
    return [wrap(p) for p in out]


def wrap(p: str, width: int = 42) -> str:
    if len(p) <= width:
        return p
    words, best = p.split(), None
    for i in range(1, len(words)):
        a, b = " ".join(words[:i]), " ".join(words[i:])
        score = max(len(a), len(b))
        if best is None or score < best[0]:
            best = (score, f"{a}\n{b}")
    return best[1]


def join(chs: list[str], q: str, voice: str, dst: Path) -> None:
    """The narration laid under the chapters, padded to each chapter's length."""
    OUT.mkdir(parents=True, exist_ok=True)
    audio, subs, marks, t0, n = OUT / "narration.wav", [], [], 0.0, 0
    with wave.open(str(VOICES / voice / f"{chs[0]}.wav"), "rb") as r:
        rate = r.getframerate()
    with wave.open(str(audio), "wb") as w:
        w.setnchannels(1)
        w.setsampwidth(2)
        w.setframerate(rate)
        for ch in chs:
            length = duration(movie(ch, q, voice))
            with wave.open(str(VOICES / voice / f"{ch}.wav"), "rb") as r:
                assert (r.getframerate(), r.getnchannels(), r.getsampwidth()) == (rate, 1, 2)
                speech = r.readframes(r.getnframes())
            lead = lead_of(ch)
            total = round(length * rate)
            frames = b"\0\0" * round(lead * rate) + speech
            frames = frames[: 2 * total] + b"\0\0" * max(total - len(frames) // 2, 0)
            w.writeframes(frames)
            marks.append((t0, f"{int(ch)}. {chapter_name(ch)}"))
            for c in timing(ch, voice):
                parts = pieces(c["text"])
                start, chars = t0 + lead + c["start"], sum(len(p) for p in parts)
                for p in parts:
                    end = start + c["secs"] * len(p) / chars
                    n += 1
                    subs.append(f"{n}\n{srt_time(start)} --> {srt_time(end)}\n{p}\n")
                    start = end
            t0 += total / rate
    (OUT / "narration.srt").write_text("\n".join(subs))
    (OUT / "chapters.txt").write_text("".join(
        f"CHAPTER{i:02d}={srt_time(t).replace(',', '.')}\nCHAPTER{i:02d}NAME={name}\n" for i, (t, name) in enumerate(marks, 1)
    ))
    # level the narration: gentle compression, then broadcast loudness
    subprocess.run([BIN / "ffmpeg", "-v", "error", "-y", "-i", audio, "-af",
                    "acompressor=threshold=-24dB:ratio=2.5:attack=8:release=120,loudnorm=I=-16:TP=-1.5:LRA=8",
                    "-ar", "48000", "-c:a", "aac", "-b:a", "192k", OUT / "narration.m4a"], env=env(), check=True)
    videos = []
    for i, ch in enumerate(chs):
        videos += (["+"] if i else []) + [str(movie(ch, q, voice))]
    subprocess.run([BIN / "mkvmerge", "-q", "-o", dst, "--title", TITLE, *videos,
                    "--language", "0:en", "--track-name", "0:Narration", OUT / "narration.m4a",
                    "--language", "0:en", "--track-name", "0:English", OUT / "narration.srt",
                    "--chapters", OUT / "chapters.txt"], env=env(), check=True)
    print(f"{dst}: {t0 / 60:.1f} min, {len(chs)} chapters, {dst.stat().st_size / 1e6:.0f} MB")


def main() -> None:
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("chapters", nargs="*", help="only these chapters, e.g. 01 02 (default: all)")
    ap.add_argument("-q", default="h", choices=tuple(RES), help="l 480p15, m 720p30, h 1080p60 (default), k 2160p60")
    ap.add_argument("-j", "--jobs", type=int, default=SLOTS, help="renders to start at once; the slots cap them anyway")
    ap.add_argument("-o", "--output", type=Path, default=ROOT / "video" / "3b1b.mkv")
    ap.add_argument("--voice", type=voice_name, default=voice_name())
    ap.add_argument("--force", action="store_true", help="render every chapter again")
    ap.add_argument("--join-only", action="store_true")
    ap.add_argument("--render-only", action="store_true", help="render, but do not join yet")
    args = ap.parse_args()
    chs = args.chapters or chapters()
    missing = [ch for ch in chs if timing(ch, args.voice) is None]
    if missing and not args.render_only:
        raise SystemExit(f"voice {args.voice} has no timing for chapters {' '.join(missing)}: run narrate.py join")
    if not args.join_only:
        with ThreadPoolExecutor(args.jobs) as pool:
            for ch, (_, said) in zip(chs, pool.map(lambda c: render(c, args.q, args.voice, args.force), chs)):
                print(f"ch{ch}: " + "; ".join(said), flush=True)
    if not args.render_only:
        join(chs, args.q, args.voice, args.output)


if __name__ == "__main__":
    main()
