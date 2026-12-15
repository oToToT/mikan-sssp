#!/usr/bin/env python3
"""Recheck every project theory, caching only the external libraries."""

import os
from pathlib import Path
import re
import sys


PROOF = Path(__file__).resolve().parent
NATIVE = PROOF.parent / "native"
TOOLS = PROOF.parent / "tools"
REPLAY = TOOLS / "mikan-replay"


def session_text():
    # Keep the original theory names (including session qualifiers). Isabelle
    # reads each source in its own import context. No concatenation or changes
    # to the imports are required. Fail on a new form of session declaration.
    sessions = {}
    for line in (PROOF / "ROOT").read_text().splitlines():
        if not line.lstrip().startswith("session "):
            continue
        match = re.fullmatch(r"session (Mikan_\w+) in (\w+) = [\w-]+ \+", line)
        if not match:
            raise ValueError(f"unrecognized session declaration: {line}")
        name, directory = match.groups()
        if directory in sessions or name in sessions.values():
            raise ValueError(f"duplicate session or directory: {line}")
        sessions[directory] = name

    theories = []
    missing = set(sessions)
    for path in sorted(PROOF.rglob("*.thy")):
        relative = path.relative_to(PROOF)
        if relative.parts[0] == "third_party":
            continue
        directory = str(relative.parent)
        if directory not in sessions:
            raise ValueError(f"no session for {relative}")
        missing.discard(directory)
        theories.append(f'"{sessions[directory]}.{path.stem}"')
    if missing or not theories:
        raise ValueError(f"empty project or missing theories in {sorted(missing)}")
    # The export of native/ROOT. Replaying it also prints the LLVM text.
    names = list(sessions.values()) + ["Mikan_Native"]
    theories += [f'"Mikan_Native.{path.stem}"' for path in sorted(NATIVE.glob("*.thy"))]
    print(f"Replaying {len(theories)} theories in {len(names)} namespaces", flush=True)
    return (
        "session Mikan_Replay_Libraries in libraries = Isabelle_LLVM_Time +\n"
        "  sessions Graph_Algorithms_Dev\n"
        '  theories "Graph_Algorithms_Dev.Bellman_Ford"\n\n'
        "session Mikan_Replay = Mikan_Replay_Libraries +\n"
        # The fresh checker has no editor. Skip only position markup and
        # require proofs even if the user has different editor preferences.
        "  options [pide_reports = false, quick_and_dirty = false, skip_proofs = false]\n"
        "  sessions\n    " + "\n    ".join(names) + "\n"
        "  theories\n    " + "\n    ".join(theories) + "\n"
    )


def main():
    if len(sys.argv) != 1:
        sys.exit("usage: proof/replay.py")
    (REPLAY / "libraries").mkdir(parents=True, exist_ok=True)
    (REPLAY / "ROOT").write_text(session_text())
    # -c cleans only the selected replay session. Its parent contains no Mikan
    # theories. Omit -b so we don't serialize an unused heap at the end.
    args = [str(PROOF / "isabelle.sh"), "build", "-v", "-c", "-o",
            "threads=" + os.environ.get("MIKAN_ISABELLE_THREADS", "8")]
    for directory in (TOOLS / "nix/afp/thys", TOOLS / "nix/graph-library",
                      PROOF / "third_party/isabelle_llvm_time/thys", PROOF, NATIVE, REPLAY):
        args.extend(["-d", str(directory)])
    args.append("Mikan_Replay")
    os.environ["MIKAN_LLVM_OUTPUT"] = str(REPLAY / "mikan_witness.ll")
    if timeout := os.environ.get("MIKAN_BUILD_TIMEOUT"):
        args = ["timeout", timeout] + args
    os.execvp(args[0], args)


if __name__ == "__main__":
    main()
