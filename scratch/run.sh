#!/bin/zsh
# usage: run.sh file.lean  -- compile one file, filter noise
cd ~/Projects/aso-turan-lean
nice lake env lean "$1" 2>&1 | grep -v "^Hint\|^Note\|apply\] _\|^$\|not explicitly referenced\|linter\|deprecated\|i̵f̵" | head -${2:-60}
