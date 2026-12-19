"""The narration script, and the voices that speak it.

A chapter's script is video/script/NN-name.txt: a header "# NN · Name", then
spoken lines "cue | sentence", on-screen directions "> ...", notes "# ...", and
blank lines where the narrator pauses longer.

A voice is a folder tools/video/voice/<name>/ with one <cue>.wav per spoken
line. `narrate.py join` lays the takes out into NN.wav and NN.json, the start
and length of every line in seconds, and those two files are all that the
scenes and build.py need from a voice: anything that writes them can narrate.

Standard library only, since the scenes, narrate.py and build.py import it,
each on its own Python.
"""

import json
import os
import re
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
SCRIPT = ROOT / "video" / "script"
TOOLS = ROOT / "tools" / "video"  # everything generated, git-ignored
VOICES = TOOLS / "voice"
LINE = re.compile(r"^([a-z0-9]+\.[a-z0-9-]+) \| (.+)$")

# Silence between two lines, and at a blank line of the script.
GAP_LINE, GAP_PARAGRAPH = 0.45, 1.0
# Seconds of silent title card before a chapter's narration (chapter 1 has its own title).
LEAD = 3.0


def voice_name(name: str | None = None) -> str:
    """The voice to use: the one named, else $MIKAN_VOICE, else "narrator"."""
    return name or os.environ.get("MIKAN_VOICE") or "narrator"


def chapters() -> list[str]:
    return sorted(p.name[:2] for p in SCRIPT.glob("[0-9][0-9]-*.txt"))


def source(chapter: str) -> Path:
    return next(SCRIPT.glob(f"{chapter}-*.txt"))


def chapter_name(chapter: str) -> str:
    """The name in the header, "# 02 · Prices"."""
    return source(chapter).read_text().splitlines()[0].split("·", 1)[1].strip()


def lead_of(chapter: str) -> float:
    return 0.0 if chapter == "01" else LEAD


def lines(chapter: str) -> list[dict]:
    """The spoken lines in order: cue, text, and the pause before the line."""
    out, pause = [], 0.0
    for raw in source(chapter).read_text().splitlines():
        if not raw.strip():
            pause = GAP_PARAGRAPH if out else 0.0
        elif m := LINE.match(raw):
            out.append({"cue": m[1], "text": m[2], "pause": max(pause, GAP_LINE) if out else 0.0})
            pause = 0.0
    return out


def layout(chapter: str, secs: dict[str, float]) -> list[dict]:
    """Start and length of every line, given how long each one is spoken."""
    out, t = [], 0.0
    for ln in lines(chapter):
        t += ln["pause"]
        out.append({"cue": ln["cue"], "start": round(t, 3), "secs": round(secs[ln["cue"]], 3), "text": ln["text"]})
        t += secs[ln["cue"]]
    return out


def estimate(chapter: str, words_per_sec: float = 2.8) -> list[dict]:
    """The layout guessed from the words, for a chapter that no voice has spoken yet."""
    return layout(chapter, {ln["cue"]: len(ln["text"].split()) / words_per_sec for ln in lines(chapter)})


def timing(chapter: str, voice: str) -> list[dict] | None:
    """The layout that `narrate.py join` wrote for this voice, if any."""
    f = VOICES / voice / f"{chapter}.json"
    return json.loads(f.read_text()) if f.exists() else None
