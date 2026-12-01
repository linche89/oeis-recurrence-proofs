for kd in "100 110" "100 150" "150 100" "200 80" "50 250" "100 200" "200 120"; do
  CFACTOR=3 timeout 1800 python -u solve_op.py 134217689 $kd 2>&1 | grep -E "nullity|Error|error"
done
echo SCAN_DONE
