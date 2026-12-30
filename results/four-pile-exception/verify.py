"""Recompute the two exceptions and, optionally, the complete search."""
import argparse
from math import prod

from minimum import search
from rectangle import FIRST, SECOND, corners, solve

V1 = [15,0,14,13,10,8,3,12,2,4,11,1,7,9,5,6]
V2 = [15,1,11,2,7,10,8,3,14,13,9,5,4,0,6,12]


def predicted(limit):
    """Count the sufficient family from its four independent slack parameters."""
    b = (limit-15)//2
    return sum(1+b-8*i-4*j-2*k for i in range(b//8+1)
               for j in range((b-8*i)//4+1)
               for k in range((b-8*i-4*j)//2+1))


def verify(full):
    assert [predicted(t) for t in (172,173,239)] == [35420,37070,134625]
    board = SECOND if full else FIRST
    f = solve(board)
    print(f'{prod(n+1 for n in board):,} positions computed directly.')
    for p,v in [(FIRST,V1),(SECOND,V2)][:1+int(full)]:
        assert corners(f,p)==v
        assert sorted(v)==list(range(16))
        assert sum(p[:3])>p[3]
        print(p, 'value',v[0], 'and fifteen distinct winning replies checked.')
    if full:
        a,b,h = search(239)
        assert (a,b,h)==(6202690,134627,[FIRST,SECOND])
        assert b-predicted(239)==len(h)
        print('All 6,202,690 sorted boards through 239, 134,627 maxima and the two exceptions passed.')


if __name__=='__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--full',action='store_true')
    verify(parser.parse_args().full)
