"""Render a chapter at preview quality and lay out what it shows at each line.

    tools/video/env/bin/python video/preview.py 01          # render, then sheets
    tools/video/env/bin/python video/preview.py 01 --no-render

The frame shown just before each spoken line ends goes into contact sheets of
3 x 3 frames, tools/video/sheets/NN-K.png, in script order, numbered in the
file names of tools/video/sheets/NN/. Lines that start before their animation
reaches them are listed as drift. A chapter that the voice has not spoken yet
is timed from its words, so it can be drafted before any narration exists.
"""

import argparse
import subprocess
import sys
from pathlib import Path

sys.dont_write_bytecode = True
sys.path.insert(0, str(Path(__file__).resolve().parent))

from build import BIN, TOOLS, env, movie, render  # noqa: E402
from narration import estimate, lead_of, timing, voice_name  # noqa: E402


def sheets(ch: str, video: Path, voice: str) -> None:
    cues = timing(ch, voice) or estimate(ch)
    out = TOOLS / "sheets" / ch
    out.mkdir(parents=True, exist_ok=True)
    for f in out.glob("*.png"):
        f.unlink()
    for i, c in enumerate(cues):
        t = lead_of(ch) + c["start"] + c["secs"] - 0.15
        subprocess.run([BIN / "ffmpeg", "-v", "error", "-y", "-ss", f"{t:.2f}", "-i", video, "-frames:v", "1", out / f"{i:03d}-{c['cue']}.png"], env=env(), check=True)
    frames = sorted(out.glob("*.png"))
    for k in range(0, len(frames), 9):
        lst = TOOLS / "tmp" / f"sheet-{ch}.txt"
        lst.write_text("".join(f"file '{f}'\n" for f in frames[k : k + 9]))
        dst = TOOLS / "sheets" / f"{ch}-{k // 9 + 1}.png"
        subprocess.run([BIN / "ffmpeg", "-v", "error", "-y", "-f", "concat", "-safe", "0", "-i", lst, "-vf", "tile=3x3:padding=6:color=white", "-frames:v", "1", dst], env=env(), check=True)
        print(f"{dst}: {', '.join(f.stem for f in frames[k : k + 9])}")


def main() -> None:
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("chapter", help="two digits, e.g. 01")
    ap.add_argument("--no-render", action="store_true")
    ap.add_argument("--voice", type=voice_name, default=voice_name())
    args = ap.parse_args()
    (TOOLS / "tmp").mkdir(parents=True, exist_ok=True)
    video = movie(args.chapter, "l", args.voice)
    if not args.no_render:
        video, said = render(args.chapter, "l", args.voice)
        print("\n".join(ln for ln in said if ln.startswith(("drift", "note"))))
    sheets(args.chapter, video, args.voice)


if __name__ == "__main__":
    main()
