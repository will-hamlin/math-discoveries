"""A direct four-dimensional table. Uses no formula, sorting or symmetry."""
import argparse
from itertools import product

FIRST = (15,38,56,64)
SECOND = (23,56,67,93)


def solve(board):
    a,b,c,d = board
    pitch = (1,a+1,(a+1)*(b+1),(a+1)*(b+1)*(c+1))
    size = pitch[-1]*(d+1)
    shifts = [sum(h for j,h in enumerate(pitch) if mask>>j & 1) for mask in range(16)]
    step = [[shifts[m] for m in range(1,16) if m & avail == m] for avail in range(16)]
    label = bytearray(size)
    i = 0
    for w,z,y in product(range(d+1),range(c+1),range(b+1)):
        u = 2*(y>0)+4*(z>0)+8*(w>0)
        for x in range(a+1):
            seen = 0
            for delta in step[u+(x>0)]:
                seen |= 1 << label[i-delta]
            label[i] = (seen ^ (seen+1)).bit_length()-1
            i+=1

    def get(p):
        if len(p)!=4 or any(v<0 or v>limit for v,limit in zip(p,board)):
            raise ValueError('Outside the box')
        return label[sum(v*h for v,h in zip(p,pitch))]
    return get


def corners(score, board):
    return [score(tuple(x-((m>>i)&1) for i,x in enumerate(board))) for m in range(16)]


def name(m):
    return ''.join(s for j,s in enumerate('ABCD') if m>>j&1)


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument('--second',action='store_true',help='use the 239-counter board')
    cli.add_argument('--bank',type=int)
    args = cli.parse_args()
    p = SECOND if args.second else FIRST
    v = corners(solve(p),p)
    print('A, B, C, D =',p,'  value =',v[0])
    if args.bank is not None:
        if args.bank<0:
            cli.error('Use a nonnegative bank size')
        if args.bank==v[0]:
            print('Go second.')
        elif args.bank>v[0]:
            print('Take',args.bank-v[0],'coins.')
        else:
            print('Take one each from',name(v.index(args.bank)))
    else:
        print('Bank   Take one from')
        for i in range(15):
            print(f'{i:>4}   {name(v.index(i))}')


if __name__=='__main__':
    main()
