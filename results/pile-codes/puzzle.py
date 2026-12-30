"""Slow Moore Nim with a separate bank. All labeled openings of the puzzle."""
import argparse
from itertools import combinations, product
from math import comb

M, A, B, C = 9, 10, 20, 40
NAMES = 'ABCDEFGHI'


def pascal(m, k, bank):
    """Count wins with m singles and k successive piles one above the running sum."""
    if min(m, k, bank) < 0:
        raise ValueError("Expected nonnegative integers")
    total = ((m + 1) << k) - 1
    return comb(m, bank >> k) if bank < total else int(bank > total)


def table(m=M, a=A, b=B, c=C):
    """Direct mex using the symmetry of the singletons. No formula is assumed."""
    w = m + 1
    col, layer = w*(a+1), w*(a+1)*(b+1)
    entries = bytearray((c+1)*layer)
    prefix = [0]*len(entries)
    for z, y, x in product(range(c+1), range(b+1), range(a+1)):
        base = z*layer + y*col + x*w
        prev = [base - dz*layer - dy*col - dx*w
                for dz, dy, dx in product((0,1), repeat=3)
                if dz <= z and dy <= y and dx <= x and dx+dy+dz]
        used = 0
        for r in range(w):
            mask = used
            for i in prev:
                mask |= prefix[i+r]
            v = (mask ^ (mask+1)).bit_length()-1
            entries[base+r] = v
            used |= 1 << v
            prefix[base+r] = used

    def score(r, x, y, z):
        if not (0 <= r <= m and 0 <= x <= a and 0 <= y <= b and 0 <= z <= c):
            raise ValueError("Board exceeds the computed range")
        return entries[z*layer+y*col+x*w+r]
    return score


def openings(score, bank):
    """Yield the labels chosen and the original sizes of the large piles touched."""
    if bank < 0:
        raise ValueError("Negative bank size")
    for r in range(M+1):
        for dx, dy, dz in product((0,1), repeat=3):
            if (r,dx,dy,dz) == (M,0,0,0):
                continue
            if score(r,A-dx,B-dy,C-dz) == bank:
                big = tuple(n for n, d in zip((A,B,C),(dx,dy,dz)) if d)
                for small in combinations(NAMES,M-r):
                    yield (''.join(small),big)


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument('bank',type=int, nargs='?', default=7)
    cli.add_argument('--count',metavar=('M','K'),nargs=2,type=int,
                     help='count for M singles and K larger piles')
    cli.add_argument('--all',action='store_true',help='list every winning selection')
    args = cli.parse_args()
    if args.bank < 0 or (args.count and min(args.count) < 0):
        cli.error('Supply nonnegative integers')
    if args.count:
        print(pascal(*args.count, args.bank))
        return
    score = table()
    total = score(M,A,B,C)
    moves = list(openings(score,args.bank))
    count = len(moves)+int(args.bank>total)
    assert count == pascal(M,3,args.bank)
    print(f'Nine singles A through I, piles 10, 20, 40. Bank {args.bank}.')
    print(f'Board value {total}. Winning starts {count}.')
    if total < args.bank:
        print('Take',args.bank-total,'bank coins.')
    if total == args.bank:
        print('Go second. The two values match.')
    for small,big in (moves if args.all else moves[:1]):
        chosen = list(small) + [str(v) for v in big]
        print('Take one from each of',', '.join(chosen)+'.')


if __name__ == '__main__':
    main()
