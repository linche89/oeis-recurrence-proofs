for kd in "100 100" "100 130" "100 160" "200 80" "200 100" "50 200" "50 300" "20 500"; do
  timeout 3000 python -u desing2.py 134217689 $kd 2>&1 | grep -E "RESULT|Error|error|assert"
done
echo SCAN_DONE
