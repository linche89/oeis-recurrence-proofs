#!/usr/bin/env python3
"""Definition-based exact checks for A172572 and its supercongruences.

Standard library only. These finite checks supplement, not replace, the proof.
"""
from functools import lru_cache
from itertools import combinations
import json


def make_counter(allow_twos=False):
    @lru_cache(None)
    def f(d):
        total = sum(d)
        if not total:
            return 1
        if total & 1:
            return 0
        if not allow_twos and 2*d[-1] > total:
            return 0
        ans = 0
        # Each term specifies the next labeled row. Sorting exploits column
        # symmetry, while retaining multiplicity by iterating every pair.
        for i,j in combinations(range(6),2):
            if d[i] and d[j]:
                e = list(d)
                e[i] -= 1
                e[j] -= 1
                ans += f(tuple(sorted(e)))
        if allow_twos:
            for i in range(6):
                if d[i] >= 2:
                    e = list(d)
                    e[i] -= 2
                    ans += f(tuple(sorted(e)))
        return ans
    return f


def main():
    f = make_counter()
    values = [f((n,)*6) for n in range(31)]
    expected = [1,90,67950,90291600,154700988750,
                306407299538340,666569141498660400,
                1548539246648239560000,3776577900841430197548750,
                9561215418596022668009737500,
                24935177268489106332174087326700]
    assert values[:len(expected)] == expected
    checks=[]
    for p in [2,3,5,7,11,13,17,19,23,29]:
        r=1
        while p**r <=30:
            for n in range(1,30//(p**r)+1):
                a,b=n*p**r,n*p**(r-1)
                assert (values[a]-values[b]) % p**(2*r)==0,(n,p,r)
                checks.append([n,p,r])
            r+=1
    f2=make_counter(True)
    h=[f2((n,)*6) for n in range(6)]
    assert h==[1,90,202410,747558000,3536978063850,19292117692187340]
    print(json.dumps({'A172572_n0_to_30':values,
                      'supercongruence_cases':checks,
                      'A172671_n0_to_5':h,
                      'states':f.cache_info().currsize,
                      'result':'PASS'},indent=2))


if __name__=='__main__':
    main()
