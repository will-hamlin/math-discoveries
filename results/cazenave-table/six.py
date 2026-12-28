"""Check the strengthened deletion bound at order six with integer arithmetic.

Fix vertex 5 as the specified maximum-degree vertex z, then permute the
other five vertices to put all neighbors of z first. Edges among those
five are unrestricted. This deliberately includes disconnected graphs.
"""
from collections import Counter
from itertools import combinations
from math import isqrt

UNIT = 10000
PAIRS = tuple(combinations(range(5),2))


def check_case(delta,mask):
    edges = [uv for j,uv in enumerate(PAIRS) if mask & (1<<j)]
    h = [sum(i in uv for uv in edges) for i in range(5)]
    d = [h[i]+int(i<delta) for i in range(5)]+[delta]
    if min(d)==0 or max(d)>delta:
        return "outside"
    if not edges:
        if delta!=5:
            raise ValueError("unexpected empty graph after deletion")
        return "star"
    budget = 1+2*len(edges)-sum(x>0 for x in h)
    edges.extend((v,5) for v in range(delta))
    if len(edges)==15:
        # R = 3, the budget is 16 and the second eigenvalue is -1.
        if budget!=16:
            raise ValueError("complete graph")
        return "complete"
    lower = sum(isqrt(UNIT**2//(d[u]*d[v])) for u,v in edges)
    y = lower**2 - 5*UNIT**2
    if y<=0 or y*y<=budget*UNIT**4:
        raise ValueError((delta,mask,"strict inequality failed"))
    return "strict"


def check():
    return Counter(check_case(delta,mask) for delta in range(1,6) for mask in range(1<<len(PAIRS)))


if __name__=="__main__":
    found = check()
    print("All",sum(found.values()),"masks and degree choices tested.")
    print(dict(found))
