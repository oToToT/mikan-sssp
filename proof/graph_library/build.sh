#!/usr/bin/env bash
# Check both specifications and the two-grid solver against them.
set -euo pipefail
exec "$(dirname "$0")/../build.sh" Mikan_Graph_Library
