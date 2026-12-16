#!/bin/sh
set -eu
cd "$(dirname "$0")"
# Request the transitive closure of exactly the imports used in this tree.
set -- $(awk '/^import Mathlib\./ {print $2}' \
  MMField/*.lean PartialBlock.lean | LC_ALL=C sort -u)
lake exe cache get "$@"
