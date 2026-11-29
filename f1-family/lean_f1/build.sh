#!/usr/bin/env bash
# build.sh [target ...] : build the F1 Lean libraries (default: all of them).
# F1/Gen3 must be generated first (see ../README.md). The full build took about 17.5 h of CPU on a laptop.
set -eu
cd "$(dirname "$0")"
if [ $# -eq 0 ]; then set -- F1Core F1Gen F1Top F1Reflect F1Gen2 F1G F1Fam F1Gen3; fi
for t in "$@"; do echo "== lake build $t"; lake build "$t"; done
