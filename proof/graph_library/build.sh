#!/usr/bin/env bash
# Check the contract against the Isabelle Graph Library.
set -euo pipefail
exec "$(dirname "$0")/../build.sh" Mikan_Graph_Library
