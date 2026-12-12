#!/usr/bin/env bash
# Check that the contract agrees with the Isabelle Graph Library (Library_Agreement.thy).
# The library needs Isabelle2025-2, so this check has its own toolchain from
# flake.nix: Isabelle2025-2, the AFP for it and the library, linked into tools/nix.
# The first run fetches them and builds the library and its AFP dependencies;
# later runs reuse the heaps cached in tools/home.
set -euo pipefail

root=$(cd "$(dirname "$0")/../.." && pwd)
tools="$root/tools"
jobs=${MIKAN_ISABELLE_JOBS:-2}
threads=${MIKAN_ISABELLE_THREADS:-4}
nix=(nix --extra-experimental-features "nix-command flakes")

for package in isabelle-2025-2 afp-2025-2 graph-library; do
  "${nix[@]}" build "$root#$package" --out-link "$tools/nix/$package"
done

export USER_HOME="$tools/home"
export TMPDIR="$tools/tmp"
mkdir -p "$USER_HOME" "$TMPDIR"
exec "$tools/nix/isabelle-2025-2/bin/isabelle" build -b -v -j "$jobs" -o threads="$threads" \
  -d "$tools/nix/afp-2025-2/thys" \
  -d "$tools/nix/graph-library" \
  -d "$root/proof/graph_library" \
  Mikan_Graph_Library
