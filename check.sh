#!/bin/sh
set -eu
cd "$(dirname "$0")"
lean --version
lake --version
lake --wfail build
lake env lean -DwarningAsError=true Audit.lean
lake env lean -DwarningAsError=true ReleaseCheck.lean
lake env leanchecker --fresh -v Solution
echo 'PASS: proof build, axiom audit, release checks and fresh kernel replay.'
