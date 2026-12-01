#!/bin/bash
# usage: run_sage.sh <args for popov_sage.py...>   (run from Windows via: wsl -d Ubuntu --exec bash run_sage.sh ...)
source ~/anaconda3/etc/profile.d/conda.sh
conda activate sage
cd /mnt/e/Code/MathResearches/OEIS_14_problems/work/p10_explicit
exec sage -python wsl/popov_sage.py "$@"
