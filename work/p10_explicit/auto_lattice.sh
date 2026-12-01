#!/bin/bash
# usage: auto_lattice.sh THRESH K HBITS [extra project_rref args...]
# waits until THRESH complete V_p*.npz exist (older than 120 s), snapshots them, runs the 59-dim symbol search.
T=$1; K=$2; HB=$3; shift 3
cd /e/Code/MathResearches/OEIS_14_problems/work/p10_explicit
while :; do
  n=$(find . -maxdepth 1 -name 'V_p*.npz' -mmin +2 | wc -l)
  [ "$n" -ge "$T" ] && break
  [ -e STOP_LATTICE ] && exit 0
  sleep 60
done
snap=lattice_snap_$T; rm -rf $snap; mkdir $snap
find . -maxdepth 1 -name 'V_p*.npz' -mmin +2 | sort | head -$T | xargs -I{} cp {} $snap/
tag="${T}_k${K}${EXTRA_TAG}"
echo "$(date +%H:%M) start lattice T=$T k=$K h=$HB $*" | tee -a lattice.log
python -u project_rref.py --pattern "$snap/V_p*.npz" --symbol --holdout 2 --k $K --height-bits $HB --out candidate59-$tag.npy "$@" > lattice_$tag.log 2>&1
echo "$(date +%H:%M) exit $? lattice T=$T k=$K" | tee -a lattice.log
tail -15 lattice_$tag.log
ls -la candidate59-$tag.npy 2>/dev/null
