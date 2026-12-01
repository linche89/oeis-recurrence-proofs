#!/bin/bash
# usage: auto_search.sh THRESH TAG project_rref-args...   ({SNAP} in args is replaced by the snapshot dir)
# waits for THRESH complete V_p*.npz (older than 2 min), snapshots the THRESH oldest-complete ones, runs project_rref at idle priority.
T=$1; TAG=$2; shift 2
cd /e/Code/MathResearches/OEIS_14_problems/work/p10_explicit
while :; do
  n=$(find . -maxdepth 1 -name 'V_p*.npz' -mmin +2 | wc -l)
  [ "$n" -ge "$T" ] && break
  [ -e STOP_LATTICE ] && exit 0
  sleep 60
done
snap=snap$T; rm -rf $snap; mkdir $snap
find . -maxdepth 1 -name 'V_p*.npz' -mmin +2 | sort | head -$T | xargs -I{} cp {} $snap/
args=("${@//\{SNAP\}/$snap}")
echo "$(date +%H:%M) start $TAG: ${args[*]}" | tee -a lattice.log
python -u idle.py project_rref.py "${args[@]}" > lattice_$TAG.log 2>&1
echo "$(date +%H:%M) exit $? $TAG" | tee -a lattice.log
tail -20 lattice_$TAG.log
