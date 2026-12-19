# The explainer video

A 3Blue1Brown-style explainer of Mikan, about 55 minutes in 18 chapters, drawn
with [Manim](https://www.manim.community/) and narrated by a text-to-speech
voice. The result is `video/3b1b.mkv` (not committed): 1080p60, the narration,
soft English subtitles and a marker per chapter.

## How it fits together

| file | what it holds |
| --- | --- |
| `script/NN-name.txt` | what is said, one line per sentence |
| `chNN.py` | what is shown: the scene of chapter NN |
| `common.py` | the look shared by the scenes, and `NarratedScene`, which times them |
| `narration.py` | the script format, the voices, and the timing of the lines |
| `narrate.py`, `engines/` | speaking the script with a text-to-speech engine |
| `preview.py` | a quick render of one chapter, as contact sheets |
| `build.py` | every chapter rendered and joined into `3b1b.mkv` |

Words and pictures meet in one place. A *voice* is a folder
`tools/video/voice/<name>/`, and the scenes read only two of its files per chapter:

- `NN.wav`, the chapter's narration (mono, 16 bit);
- `NN.json`, the start and length in seconds of every line in it:
  `[{"cue": "c04.ball", "start": 12.3, "secs": 4.1, "text": "..."}, ...]`.

A scene never says how long to wait. It says `self.at("c04.ball")`, which means
"when that line starts", so the pictures follow any voice. A chapter that no
voice has spoken yet is timed from its word count, so scenes can be drafted
before any narration exists.

Everything generated (renders, takes, caches) goes to `tools/video/`, which
git ignores.

## The script

```
# 04 · Cuts and merges

c04.plan | A correction is a recursion: split the region into pieces, ...

> A region as a blob of vertices; a center dot; a ball grows outward as vertices light up.
c04.ball | A split grows a ball around a vertex called its center.
c04.outball | The out-ball of radius r holds every vertex that the center reaches ...
```

The first line names the chapter. `cue | sentence` is spoken, and the cue is
how scenes refer to the sentence. `>` lines describe the picture and `#` lines
are notes; neither is spoken. A blank line makes a longer pause.

## Making the video

Build the tools once (Manim, TeX, ffmpeg, mkvtoolnix, pinned by the flake):

```sh
nix build .#video --out-link tools/video/env
PY=tools/video/env/bin/python
```

Then, for a voice called `narrator` (or `--voice NAME` on every command, or
`MIKAN_VOICE=NAME`):

```sh
$TTS_PY video/narrate.py speak --engine fish-s2   # 1. speak every line
$TTS_PY video/narrate.py check                    # 2. Whisper reads every take back
$TTS_PY video/narrate.py report                   #    takes that strayed from the script
$TTS_PY video/narrate.py speak --retake           #    speak those again
$PY video/narrate.py join                         # 3. NN.wav and NN.json per chapter
$PY video/preview.py 04                           # 4. look at a chapter
$PY video/build.py                                # 5. video/3b1b.mkv
```

`$TTS_PY` is a Python that has what the engine needs (below). Check needs
`transformers` and `torch`; the Python of the speech engine usually has both.
Speaking and checking run separately, so the two models never share memory.

Later changes are cheap. `speak` speaks only the lines whose text changed,
`join` keeps a chapter's timing file when nothing in it moved, and `build.py`
renders again only the chapters whose scene, script, shared code or timing
changed.

### Checking the pictures

`preview.py NN` renders chapter NN at 480p15 and writes
`tools/video/sheets/NN-K.png`: 3 × 3 frames, each taken just before a line
ends, in script order. These show whether every sentence has its picture.
It also reports *drift*, a line that starts before its animation is ready
for it. Fix drift by shortening the animations before that cue.

At most two renders run at once, whoever starts them. A render waits for a free
slot, so builds and previews side by side do not crowd memory.

## Another voice, or another text-to-speech engine

A voice remembers its engine and options in `voice.json`, so only the first
`speak` names them. To start a new voice, pick a new name:

```sh
$TTS_PY video/narrate.py speak --voice calm --engine fish-s2 \
  --opt ref_wav=path/to/clip.wav --opt ref_text="the clip's exact words"
$PY video/narrate.py join --voice calm
$PY video/build.py --voice calm -o video/3b1b-calm.mkv
```

Each voice renders into its own `tools/video/media/<voice>/`, so voices never
mix.

Engines in `engines/`:

- `fish-s2`: Fish S2 Pro on Apple Silicon, through a `voice_tts` checkout. Run
  `narrate.py` with that checkout's Python. Options: `ref` or
  `ref_wav`+`ref_text` (the voice to clone), `bits`, `batch`.
- `command`: any program with a command line, run once per sentence. For
  example, the voices built into macOS:

  ```sh
  $PY video/narrate.py speak --voice mac --engine command \
    --opt cmd='say -o {wav} --file-format=WAVE --data-format=LEI16@24000 {text}'
  ```

To add an engine, write `engines/<name>.py` with a class `Engine(opts)` that
has a `batch` size and a method `speak(texts, wavs)` writing one wav file per
sentence. Or skip `narrate.py`: anything that writes `NN.wav` and `NN.json` in a
voice folder can narrate.

### Pronunciation

The script is written for reading. `SAY` in `narrate.py` respells words for
every voice; for example, Dijkstra is spoken "Dykstra". A voice can add its own
respellings in `voice.json`:

```json
{"engine": "command", "opts": {"cmd": "..."}, "say": {"Mikan": "Mee-kahn"}}
```

Only the spoken text changes: subtitles and pictures keep the spelling of the
page. Each take records what it said, so a new respelling makes `speak` redo
exactly the lines it touches.
