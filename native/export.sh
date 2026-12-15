#!/usr/bin/env bash
set -euo pipefail

here=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
root=$(CDPATH= cd -- "$here/.." && pwd)
if [[ $# -gt 1 ]]; then
    echo 'usage: export.sh [output.ll]' >&2
    exit 2
fi
out=${1:-"$here/generated/mikan_witness.ll"}
mkdir -p -- "$(dirname -- "$out")"
out=$(CDPATH= cd -- "$(dirname -- "$out")" && pwd)/$(basename -- "$out")
opt="$root/tools/nix/llvm/bin/opt"
if [[ ! -x $opt ]]; then
    echo 'LLVM is not installed. Run proof/setup.sh first.' >&2
    exit 1
fi
scratch=$(mktemp "${out}.XXXXXX")
checked=$(mktemp "${out}.XXXXXX")
trap 'rm -f -- "$scratch" "$checked"' EXIT

cd -- "$root"
# Always regenerate the output even if the proof sessions are up to date.
MIKAN_LLVM_OUTPUT=$scratch proof/isabelle.sh build -c -v \
    -d tools/nix/afp/thys -d tools/nix/graph-library \
    -d proof/third_party/isabelle_llvm_time/thys -d proof -d native \
    -o threads="${MIKAN_ISABELLE_THREADS:-4}" Mikan_Native
test -s "$scratch"
# Isabelle-LLVM prints typed pointers. Parse the text with LLVM, run its
# verifier and print the same module with opaque pointers.
{
    echo '; Exported from the proof by native/export.sh; see native/README.md.'
    "$opt" -S -passes=verify < "$scratch"
} > "$checked"
chmod 644 "$checked"
mv -- "$checked" "$out"
printf 'Exported %s\n' "$out"
