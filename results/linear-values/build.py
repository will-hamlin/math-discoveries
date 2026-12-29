"""Address vertices and edges of a connected LinkStones graph of any positive value."""
import argparse
from dataclasses import dataclass
from bisect import bisect_right


def mul(a, z, q):
    """Polynomial multiplication modulo X^2+X+1 or X^3+X+1."""
    v = 0
    while z:
        if z & 1:
            v ^= a
        a <<= 1
        if a & q:
            a ^= q+3
        z >>= 1
    return v


def letter(j, x, t, q):
    v = 0
    while t > q:
        t //= q
        a, j = divmod(j, t)
        z, x = divmod(x, t)
        v ^= mul(a, z, q)
    return v ^ j


def missed(j, v, t, q, copies, cut):
    """The omitted neighbors are one entry per column, then cut from the end."""
    y, x = divmod(v, copies*t)
    return x < copies*t-cut and y == letter(j, x % t, t, q)


@dataclass(frozen=True)
class Block:
    start: int      # first vertex index
    m: int          # first offered score
    t: int          # number of selectors, or 1 for a base clique
    c: int = 0      # number of copies on B
    r: int = 0      # number of copies on D
    pad: int = 0

    @property
    def b(self):
        return self.m+self.c*self.t

    @property
    def d(self):
        return 8*self.r*self.t+self.pad

    @property
    def order(self):
        return self.t+self.b+self.d

    def adjacent(self, u, v):
        """Local indices, with 0 <= u < v < order."""
        if not self.c:
            return True
        if u >= self.t:
            return u >= self.t+self.b
        if v < self.t:
            return True
        if v < self.t+self.b:
            return not missed(u, v-self.t, self.t, 4, self.c, u)
        return not missed(u, v-self.t-self.b, self.t, 8, self.r, 0)


def large(start, n, k):
    """For 224 < n <= k, return a block offering [n-t,n)."""
    t = 1 << (((n-1)//28).bit_length()-1)
    p, m = (n-1)//t, n-t
    h = (p-1)//3
    c = h-int(k >= m+h*t)
    r = p+2-c
    pad = int(t+m+c*t+8*r*t == k+1)
    return Block(start, m, t, c, r, pad)


class Construction:
    """Hub 0. Leaves 1 to k+1. Consecutive blocks after that, large ones first."""
    def __init__(self, k):
        if k < 1:
            raise ValueError("The construction requires a positive integer")
        self.k = k
        self.parts = []
        self.order = k+2
        n = k
        while n > 224:
            section = large(self.order, n, k)
            self.parts.append(section)
            self.order += section.order
            n = section.m
        for score in range(n):
            section = Block(self.order, score, 1)
            self.parts.append(section)
            self.order += section.order

        self.offsets = [a.start for a in self.parts]

    def opening(self, score):
        """A dot whose opening leaves the requested score, for 0 <= score < k."""
        if 0 <= score < self.k:
            for part in self.parts:
                if part.m <= score < part.m+part.t:
                    return part.start+score-part.m
        raise ValueError("Requested score is outside [0,k)")

    def edge(self, u, v):
        u, v = sorted((u, v))
        if u < 0 or v >= self.order:
            raise IndexError("Vertex outside the graph")
        if u == v:
            return False
        if not u:
            return True
        if u <= self.k+1:
            return False
        part = self.parts[bisect_right(self.offsets, u)-1]
        return (v < part.start+part.order and
                part.adjacent(u-part.start, v-part.start))


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("k", type=int)
    ap.add_argument("--opening", type=int)
    ap.add_argument("--edge", type=int, nargs=2, metavar=("U", "V"))
    args = ap.parse_args()
    try:
        graph = Construction(args.k)
        print("Value", graph.k, "vertices", graph.order,
              "blocks", len(graph.parts), "hub 0")
        if args.opening is not None:
            print("Opening for score", args.opening, "at vertex", graph.opening(args.opening))
        if args.edge is not None:
            print("Edge", *args.edge, graph.edge(*args.edge))
    except (IndexError, ValueError) as err:
        ap.error(str(err))


if __name__ == "__main__":
    main()
