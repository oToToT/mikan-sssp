"""Speak the narration in video/script/ with a text-to-speech engine, check
every take, and lay the takes out into one track per chapter.

    narrate.py speak --voice NAME --engine fish-s2 --opt bits=8   # first time
    narrate.py speak --voice NAME 03 04     # again: only new or changed lines
    narrate.py check --voice NAME           # Whisper reads each new take back
    narrate.py report --voice NAME          # length, and the takes that strayed
    narrate.py speak --voice NAME --retake  # speak those again
    narrate.py speak --voice NAME --cues c04.ball,c12.whole   # or exactly these
    narrate.py join --voice NAME            # NN.wav and NN.json per chapter

With no chapters, every chapter is meant; NAME defaults to $MIKAN_VOICE, else
"narrator". A voice lives in tools/video/voice/NAME/: a <cue>.wav per line,
takes.json (what each take said, and how its check went) and voice.json (its
engine, the engine's options and its own pronunciations), so later runs need
only --voice.

Run each step on a Python that has what it needs. speak: the engine's (for
fish-s2, a voice_tts checkout's; for command, any). check: transformers and
torch. join: numpy, scipy and soundfile, e.g. tools/video/env/bin/python.
Speaking and checking are separate runs, so the speech model and Whisper are
never in memory together.

An engine is a file video/engines/<name>.py with a class Engine(opts) that has
a `batch` size and a method speak(texts, wavs) writing one mono wav per text.
"""

import argparse
import importlib.util
import json
import re
import sys
import time
from math import gcd
from pathlib import Path

sys.dont_write_bytecode = True
sys.path.insert(0, str(Path(__file__).resolve().parent))

import numpy as np  # noqa: E402
import soundfile as sf  # noqa: E402

from narration import ROOT, VOICES, chapters, layout, lines, voice_name  # noqa: E402

# How a word on the page should be said, for every voice; a voice adds its own
# in voice.json under "say". Only the spoken text changes: subtitles and screen
# keep the page's spelling. Each take records what it said, so a new entry here
# re-speaks exactly the lines it changes.
SAY = {
    "Dijkstra": "Dykstra",  # DIKE-struh, not "didge"
    "Bellman–Ford": "Bellman-Ford",
    "–": ", ",
}

# A take is off if Whisper hears too different a sentence, or if it is far too
# fast or slow (a skipped clause, or rambling).
MAX_WER = 0.12
WORDS_PER_SEC = (1.6, 4.6)
WHISPER = "openai/whisper-large-v3-turbo"
RATE = 48000  # every chapter track, whatever rate the engine speaks at


class Voice:
    def __init__(self, name: str):
        self.dir = VOICES / name
        f, t = self.dir / "voice.json", self.dir / "takes.json"
        self.conf = json.loads(f.read_text()) if f.exists() else {}
        self.takes = json.loads(t.read_text()) if t.exists() else {}
        self.say = {**SAY, **self.conf.get("say", {})}

    def spoken(self, text: str) -> str:
        for a, b in self.say.items():
            text = text.replace(a, b)
        return text

    def wav(self, cue: str) -> Path:
        return self.dir / f"{cue}.wav"

    def save(self) -> None:
        self.dir.mkdir(parents=True, exist_ok=True)
        for name, data in (("voice.json", self.conf), ("takes.json", self.takes)):
            tmp = self.dir / f"{name}.tmp"
            tmp.write_text(json.dumps(data, indent=1, ensure_ascii=False) + "\n")
            tmp.replace(self.dir / name)


def script(chs: list[str]) -> list[dict]:
    return [ln for ch in chs or chapters() for ln in lines(ch)]


def is_off(t: dict) -> bool:
    if "wer" not in t:
        return False
    wps = len(t["text"].split()) / max(t["secs"], 0.1)
    return t["wer"] > MAX_WER or not WORDS_PER_SEC[0] <= wps <= WORDS_PER_SEC[1]


def load_engine(name: str, opts: dict):
    f = ROOT / "video" / "engines" / f"{name.replace('-', '_')}.py"
    if not f.exists():
        have = ", ".join(p.stem.replace("_", "-") for p in f.parent.glob("*.py"))
        raise SystemExit(f"no engine {name}: there are {have}")
    spec = importlib.util.spec_from_file_location(f.stem, f)
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod.Engine(opts)


def speak(args) -> None:
    v = Voice(args.voice)
    if args.engine and args.engine != v.conf.get("engine"):
        v.conf = {"engine": args.engine, "opts": {}, **{k: x for k, x in v.conf.items() if k == "say"}}
    if "engine" not in v.conf:
        raise SystemExit(f"{v.dir} is a new voice: name its engine with --engine")
    v.conf.setdefault("opts", {}).update(args.opt)
    todo = []
    for ln in script(args.chapters):
        cue, text, t = ln["cue"], ln["text"], v.takes.get(ln["cue"])
        if args.cues and cue not in args.cues:
            continue
        stale = t is None or t["text"] != text or t.get("said") != v.spoken(text) or not v.wav(cue).exists()
        if args.cues or stale or (args.retake and is_off(t)):
            todo.append(ln)
    v.save()
    if not todo:
        print("nothing to speak", file=sys.stderr)
        return
    print(f"{len(todo)} lines to speak with {v.conf['engine']}", file=sys.stderr)
    engine = load_engine(v.conf["engine"], v.conf["opts"])
    todo.sort(key=lambda ln: len(ln["text"]))  # similar lengths share a batch
    t0 = time.time()
    for s in range(0, len(todo), engine.batch):
        group = todo[s : s + engine.batch]
        engine.speak([v.spoken(ln["text"]) for ln in group], [v.wav(ln["cue"]) for ln in group])
        for ln in group:
            old = v.takes.get(ln["cue"], {})
            secs = sf.info(v.wav(ln["cue"])).duration
            v.takes[ln["cue"]] = {"text": ln["text"], "said": v.spoken(ln["text"]), "secs": round(secs, 2), "tries": old.get("tries", 0) + 1}
        v.save()
    print(f"spoke {len(todo)} lines in {time.time() - t0:.0f}s", file=sys.stderr)


NUM = {w: str(i) for i, w in enumerate("zero one two three four five six seven eight nine ten eleven twelve".split())}


def words(norm, text: str) -> list[str]:
    """Whisper's own normalizer, plus forgiveness for the forms of a number and its sign."""
    out = []
    for w in norm(text.replace("–", " ")).replace("-", " ").split():
        w = NUM.get(w, w)
        if w not in {"minus", "and", "a", "the"}:
            out.append(w)
    return out


def edit_distance(r: list[str], h: list[str]) -> int:
    d = list(range(len(h) + 1))
    for i, rw in enumerate(r, 1):
        prev, d[0] = d[0], i
        for j, hw in enumerate(h, 1):
            prev, d[j] = d[j], min(d[j] + 1, d[j - 1] + 1, prev + (rw != hw))
    return d[-1]


def read(path: Path) -> tuple[np.ndarray, int]:
    x, sr = sf.read(path, dtype="float32", always_2d=True)
    return x.mean(axis=1), sr


def resample(x: np.ndarray, sr: int, rate: int) -> np.ndarray:
    from scipy.signal import resample_poly

    g = gcd(sr, rate)
    return x if sr == rate else resample_poly(x, rate // g, sr // g).astype(np.float32)


def check(args) -> None:
    import torch
    from transformers import pipeline

    v = Voice(args.voice)
    cues = [ln["cue"] for ln in script(args.chapters) if ln["cue"] in v.takes and ("wer" not in v.takes[ln["cue"]] or args.all)]
    print(f"{len(cues)} takes to check", file=sys.stderr)
    device = "mps" if torch.backends.mps.is_available() else "cuda" if torch.cuda.is_available() else "cpu"
    pipe = pipeline("automatic-speech-recognition", model=WHISPER, device=device, dtype=torch.float32 if device == "cpu" else torch.float16)
    for i, cue in enumerate(cues, 1):
        heard = pipe({"raw": resample(*read(v.wav(cue)), 16000), "sampling_rate": 16000}, generate_kwargs={"language": "en", "task": "transcribe"})["text"].strip()
        page = heard
        for word, say in v.say.items():  # a respelled word heard as said is right
            if word.isalpha():
                page = re.sub(rf"\b(?:{re.escape(say)}|{word})\b", word, page, flags=re.I)
        r, h = words(pipe.tokenizer.normalize, v.takes[cue]["text"]), words(pipe.tokenizer.normalize, page)
        v.takes[cue]["heard"] = heard
        v.takes[cue]["wer"] = round(edit_distance(r, h) / max(len(r), 1), 3)
        if i % 10 == 0 or i == len(cues):
            v.save()
            print(f"[{i}/{len(cues)}]", file=sys.stderr, flush=True)
    v.save()
    report(args)


def report(args) -> None:
    v = Voice(args.voice)
    secs, off = 0.0, []
    for ln in script(args.chapters):
        cue, text, t = ln["cue"], ln["text"], v.takes.get(ln["cue"])
        if t is None or t["text"] != text:
            off.append((cue, "not spoken yet", ""))
            continue
        secs += t["secs"]
        if is_off(t):
            wps = len(text.split()) / t["secs"]
            off.append((cue, f"wer {t['wer']:.2f}, {wps:.1f} words/s, try {t['tries']}", t.get("heard", "")))
    print(f"{secs / 60:.1f} min of speech; {len(off)} takes off")
    for cue, why, heard in off:
        print(f"  {cue}: {why}" + (f"\n      heard: {heard}" if heard else ""))


def join(args) -> None:
    """One track per chapter, every take trimmed and leveled, and the start and
    length of each line in NN.json: what the scenes time their animations by."""
    v = Voice(args.voice)
    for ch in args.chapters or chapters():
        takes, secs = [], {}
        for ln in lines(ch):
            t = v.takes.get(ln["cue"])
            if t is None or t["text"] != ln["text"] or not v.wav(ln["cue"]).exists():
                raise SystemExit(f"{ln['cue']} is not spoken yet: run speak first")
            x, sr = read(v.wav(ln["cue"]))
            x = trim(x, sr)
            secs[ln["cue"]] = len(x) / sr
            x = resample(x, sr, RATE)
            takes.append((ln["pause"], x * speech_gain(x, RATE)))
        track = np.concatenate([np.concatenate([np.zeros(round(p * RATE), np.float32), x]) for p, x in takes])
        sf.write(v.dir / f"{ch}.wav", track, RATE, subtype="PCM_16")
        cues = json.dumps(layout(ch, secs), indent=1, ensure_ascii=False) + "\n"
        f = v.dir / f"{ch}.json"
        if not f.exists() or f.read_text() != cues:  # an unchanged timing keeps its renders
            f.write_text(cues)
        print(f"{v.dir / ch}.wav: {len(track) / RATE / 60:.1f} min, {len(takes)} lines")


def trim(x: np.ndarray, sr: int, floor_db: float = -45.0, keep: float = 0.05) -> np.ndarray:
    """Cut the silence at both ends, keeping `keep` seconds of it."""
    w = int(0.01 * sr)
    level = np.sqrt(np.convolve(x * x, np.ones(w) / w, "same"))
    on = np.flatnonzero(level > 10 ** (floor_db / 20))
    if not len(on):
        return x
    k = int(keep * sr)
    return x[max(on[0] - k, 0) : on[-1] + k]


def speech_gain(x: np.ndarray, sr: int, target_db: float = -20.0, peak_db: float = -1.0) -> float:
    """Static gain putting the louder (speech) half of 50 ms frames at target_db, peak capped."""
    hop = max(1, int(sr * 0.05))
    n = len(x) // hop
    e = np.sqrt((x[: n * hop].reshape(n, hop) ** 2).mean(axis=1)) + 1e-9
    gain = 10 ** (target_db / 20) / np.median(e[e >= np.median(e)])
    return float(min(gain, 10 ** (peak_db / 20) / (np.abs(x).max() + 1e-9)))


def option(s: str) -> tuple[str, str]:
    k, _, x = s.partition("=")
    return k, x


def main() -> None:
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("cmd", choices=("speak", "check", "report", "join"))
    ap.add_argument("chapters", nargs="*", help="chapter numbers such as 01 07 (default: all)")
    ap.add_argument("--voice", type=voice_name, default=voice_name(), help="folder under tools/video/voice/")
    ap.add_argument("--engine", help="speak: a file of video/engines/, e.g. fish-s2 or command; kept in voice.json")
    ap.add_argument("--opt", type=option, action="append", default=[], metavar="KEY=VALUE", help="speak: an engine option, kept in voice.json")
    ap.add_argument("--retake", action="store_true", help="speak: also redo the takes whose check failed")
    ap.add_argument("--cues", type=lambda s: set(s.split(",")), default=set(), help="speak: redo exactly these takes, e.g. c02.nonneg,c04.ball")
    ap.add_argument("--all", action="store_true", help="check: check again the takes already checked")
    args = ap.parse_args()
    args.opt = dict(args.opt)
    {"speak": speak, "check": check, "report": report, "join": join}[args.cmd](args)


if __name__ == "__main__":
    main()
