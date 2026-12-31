"""Rebuild the compact lookup for the small part of residue two from legal moves."""
from functools import cache
from itertools import combinations


@cache
def loses(x):
    for select in combinations([i for i, v in enumerate(x) if v], 3):
        y = tuple(sorted(v - (i in select) for i, v in enumerate(x)))
        if loses(y):
            return False
    return True


def book():
    bits = 0
    for a in range(9):
        for q in range(1, 17):
            for m in range(4):
                # m is the smaller of the second and fourth gaps.
                b = m + max(0, q - 2*a)
                d = m + max(0, 2*a - q)
                for c in range(3):
                    for h in range(13):
                        if (q + h) % 3 != 2:
                            continue
                        g = (h + 2)//3
                        i = (((a*16+q-1)*4+m)*3+c)*5+g
                        x = (a,a+b,a+b+c,a+b+c+d,a+b+c+d+h)
                        if loses(x):
                            bits |= 1 << i
    return bits


if __name__ == '__main__':
    print(hex(book()))
