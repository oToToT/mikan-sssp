#!/usr/bin/env bash
# Run the pinned Isabelle2026 with all of its state inside the repository:
# settings and heaps under tools/home, temporary files under tools/tmp.
#
#   proof/isabelle.sh build ...      # see proof/build.sh
#   proof/isabelle.sh jedit -d tools/nix/afp/thys -d tools/nix/graph-library \
#     -d proof/third_party/isabelle_llvm_time/thys -d proof -l Isabelle_LLVM_Time
set -euo pipefail

root=$(cd "$(dirname "$0")/.." && pwd)
tools="$root/tools"
isabelle="$tools/nix/isabelle/bin/isabelle"

if [ ! -x "$isabelle" ]; then
  echo "Isabelle2026 is not installed. Run proof/setup.sh first." >&2
  exit 1
fi

export USER_HOME="$tools/home"
export TMPDIR="$tools/tmp"
mkdir -p "$USER_HOME" "$TMPDIR"
exec "$isabelle" "$@"
