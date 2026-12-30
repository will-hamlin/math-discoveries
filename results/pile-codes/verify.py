"""Independent enumeration and literal game tests. Standard library only."""
import argparse
from collections import Counter
from functools import lru_cache
from itertools import combinations_with_replacement, product
from math import comb
from pathlib import Path
import re
import subprocess
import sys

from puzzle import table, openings, pascal


def picks(x):
    """Keep labeled selections distinct, even on equal piles. Include the pass."""
    return product(*(range(max(i-1,0),i+1) for i in x))


def mex(values):
    hits = set(values)
    v = 0
    while v in hits:
        v += 1
    return v


@lru_cache(None)
def direct(x):
    return mex(direct(tuple(sorted(t for t in y if t))) for y in picks(x) if y != x)


def small(full):
    # Literal rule on labeled piles and a separate heap. No numeric values.
    positions = {}
    n = 6 if full else 4
    for x in product(range(n),repeat=4):
        children = [y for y in picks(x) if y != x]
        label = direct(x)
        for b in range(17):
            pile = [y for y in children if not positions[y,b]]
            bank = [i for i in range(b) if not positions[x,i]]
            positions[x,b] = bool(pile or bank)
            assert positions[x,b] == (label != b)
            assert pile == [y for y in children if direct(y) == b]
            assert bank == ([label] if label < b else [])
    print(f'Literal minimax matched all moves in {len(positions):,} four-pile and bank positions.')


def short(full):
    tests = blocks = pairs = extremes = 0
    width = 6 if full else 4
    for r in range(6 if full else 5):
        for x in combinations_with_replacement(range(1,width+1),r):
            s = sum(x)
            if s > (18 if full else 11):
                continue
            odd = sum(n%2 for n in x)
            h = Counter(direct(y) for y in picks(x))
            assert h[0] == 1
            tests += 1
            if all(v>=sum(x[:i]) for i,v in enumerate(x)):
                peak = not x or (x[0]%2 and odd == 1)
                assert (direct(x) == 2**len(x)-1) == peak
                extremes += 1
            if odd == 1:
                assert direct(x+(s-1,)) == 1
            for n in range(s,s+4):
                a,b = direct(x+(n,)),direct(x+(n+1,))
                assert sorted((a,b)) == [2*direct(x),2*direct(x)+1]
                if odd == 1:
                    assert a == 2*direct(x) + (n-s)%2
                pairs += 1
                if n>s:
                    c = Counter(direct(y) for y in picks(x+(n,)))
                    assert c == Counter({2*k+i:v for k,v in h.items() for i in (0,1)})
                    blocks += 1
    print(f'{tests:,} bases, {pairs:,} pairs, {blocks:,} complete distributions and {extremes:,} top tests.')


def puzzle(full):
    score = table()
    assert score(9,10,20,40) == 79
    # Test every digit in the Lean certificate against an independent, larger table.
    src = (Path(__file__).parent/'lean'/'Book.lean').read_text(encoding='utf-8')
    rows = re.findall(r'0x([0-9a-f]{420})',src)
    assert len(rows) == 40
    for z,t in enumerate(rows):
        for j,d in enumerate(reversed(t)):
            y,a = divmod(j,20)
            x,r = divmod(a,2)
            assert int(d,16)==score(r,x,y,z)
    seen = set()
    for b in range(90):
        choices = list(openings(score,b))
        assert len(choices)+int(b>79) == pascal(9,3,b)
        assert all(m not in seen for m in choices)
        seen.update(choices)
        if b<79:
            assert all(len(s)==9-b//8 for s,_ in choices)
            assert len({s for s,_ in choices})==len(choices)
        if b==7:
            assert choices == [('ABCDEFGHI',(10,))]
        if b==8:
            assert len(choices)==9 and all(len(s)==8 and t==(10,40) for s,t in choices)
    assert len(seen)==4095
    assert pascal(1000,1000,500<<1000)==comb(1000,500)
    print('All 4,095 labeled selections and 16,800 certificate digits checked.')
    if full:
        entries = {}
        edges = 0
        for x,y,z in product(range(11),range(21),range(41)):
            candidates = list(picks((x,y,z)))
            for r in range(10):
                used = set()
                for u in candidates:
                    for s in range(r+1-int(u==(x,y,z))):
                        used.add(entries[u,s])
                        edges += 1
                v = mex(used)
                entries[(x,y,z),r] = v
                assert score(r,x,y,z)==v
        print(f'Direct recurrence matched {len(entries):,} positions with {edges:,} options.')


def families(full):
    total = 0
    for m in range(13 if full else 6):
        for k in range(4):
            q = [0,0,0]
            for j in range(k):
                q[j] = (m+1)<<j
            s = table(m,*q)
            assert s(m,*q)==m+sum(q)
            for r in range(m+1):
                seen = {s(r,*y) for y in picks(q)}
                assert seen == set(range(r<<k,(r+1)<<k))
                total += 1
    print(f'{total} full blocks of target values, including empty bases and no added piles.')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--full', action='store_true')
    large = parser.parse_args().full
    subprocess.run([sys.executable, '-B', str(Path(__file__).with_name('generate.py'))],check=True)
    small(large)
    short(large)
    puzzle(large)
    families(large)
