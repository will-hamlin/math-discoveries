"""Exhaustive search by total. Keep one entry per multiset of four pile sizes."""
from collections import Counter
from itertools import combinations
from math import comb
import argparse


def sorted_positions(total):
    for a in range(total//4+1):
        left = total-a
        for b in range(a,left//3+1):
            for c in range(b,(left-b)//2+1):
                yield a,b,c,left-b-c


def search(limit=173):
    if not 0<=limit<=300:
        raise ValueError('Use a total from 0 through 300')
    # A convenient rank for nondecreasing quadruples, independent of visit order.
    # 255 marks a rank not yet visited. The recurrence reads only smaller totals.
    labels = bytearray([255])*comb(limit+4,4)
    b2 = [comb(i+1,2) for i in range(limit+1)]
    c3 = [comb(i+2,3) for i in range(limit+1)]
    d4 = [comb(i+3,4) for i in range(limit+1)]
    cuts = [tuple(int(j in t) for j in range(4))
            for r in range(1,5) for t in combinations(range(4),r)]
    checked = peak = 0
    exceptions = []
    levels = Counter()
    for total in range(limit+1):
        for a,b,c,d in sorted_positions(total):
            seen = 0
            for i,j,u,v in cuts:
                if a<i or b<j or c<u or d<v:
                    continue
                # Only decrements of the first members of any tied block are needed.
                if (a==b and i<j) or (b==c and j<u) or (c==d and u<v):
                    continue
                rank = (a-i)+b2[b-j]+c3[c-u]+d4[d-v]
                w = labels[rank]
                assert w<16
                seen |= 1<<w
            value = 0
            while seen & (1<<value):
                value += 1
            rank = a+b2[b]+c3[c]+d4[d]
            assert labels[rank]==255
            labels[rank] = value
            checked += 1
            levels[total] += 1
            if value==15:
                peak += 1
                if not (a%2 and b%2==c%2==d%2==0 and b>a and c>a+b and d>a+b+c):
                    exceptions.append((a,b,c,d))
    # Independently count the partitions using differences between neighboring piles.
    ways = [1]+[0]*limit
    for j in range(1,5):
        for t in range(j,limit+1):
            ways[t]+=ways[t-j]
    assert all(levels[t]==ways[t] for t in range(limit+1))
    assert checked==sum(ways)
    return checked,peak,exceptions


if __name__=='__main__':
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument('limit',type=int,nargs='?',default=173)
    args=cli.parse_args()
    n,p,e=search(args.limit)
    print(n,'sorted positions,',p,'of value 15,',len(e),'exceptions.')
    print('Exceptions',e)
