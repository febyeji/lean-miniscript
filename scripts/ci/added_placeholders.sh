#!/usr/bin/env bash
set -euo pipefail

# Scan literal added lines, including comments and strings. Use explanatory prose
# without standalone placeholder keywords when the conservative grep flags it.
patch=$(git diff --no-ext-diff --no-textconv --no-color --unified=0 --output-indicator-new='>' "$1" "${2:-HEAD}" -- '*.lean')
if grep -E '^>.*\<(axiom|sorry|admit)\>' <<< "$patch"; then
  exit 1
fi
