#!/bin/sh
set -eu
cd "$(dirname "$0")"
lean --version
lake --version
lake --wfail build
lake env lean -DwarningAsError=true Audit.lean
lake env leanchecker --fresh -v MMField
echo 'PASS: project build, theorem interfaces, axiom audit and fresh kernel replay.'
