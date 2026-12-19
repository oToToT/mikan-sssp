"""Any text-to-speech program with a command line, run once per line.

Option:
  cmd   a shell command with {text} and {wav} in it, both quoted for you, e.g.
        cmd='say -o {wav} --file-format=WAVE --data-format=LEI16@24000 {text}'
"""

import shlex
import subprocess
from pathlib import Path


class Engine:
    batch = 1

    def __init__(self, opts: dict):
        if "cmd" not in opts:
            raise SystemExit("the command engine needs --opt cmd='... {text} ... {wav} ...'")
        self.cmd = opts["cmd"]

    def speak(self, texts: list[str], wavs: list[Path]) -> None:
        for text, wav in zip(texts, wavs):
            cmd = self.cmd.replace("{text}", shlex.quote(text)).replace("{wav}", shlex.quote(str(wav)))
            subprocess.run(cmd, shell=True, check=True)
