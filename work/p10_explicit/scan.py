import sys, os
os.environ['CFACTOR'] = '3'
from solve_op import solve
p = 134217689
for k, Dp in [(100, 70), (100, 90), (100, 110), (150, 70), (200, 60), (50, 150), (50, 200)]:
    nul, _ = solve(p, k, Dp)
    print('k=%d order=%d Dp=%d nullity=%d' % (k, 406+k, Dp, nul), flush=True)
