#!/bin/sh
set -eu
cd "$(dirname "$0")"
# Include the public imports introduced by the Lean module system.
set -- $(awk '$1 == "import" && $2 ~ /^Mathlib\./ {print $2}
              $1 == "public" && $2 == "import" && $3 ~ /^Mathlib\./ {print $3}' \
  MMField/*.lean ./*.lean | LC_ALL=C sort -u)
test "$#" -gt 0
lake exe cache get "$@"
