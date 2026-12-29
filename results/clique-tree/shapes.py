"""Small, unlabelled trees encoded by sorted child shapes."""

from functools import cache

from rooms import tree


def shapes(n):
    # Each rooted tree is a multiset of smaller rooted trees. Retain
    # the lexicographically smallest rooted code over all possible roots.
    def encode(v, p):
        return "(" + "".join(sorted(encode(w, v) for w in adj[v] if w != p)) + ")"

    for code in rooted_codes(n):
        stack = []
        edges = []
        index = 0
        for ch in code:
            if ch == "(":
                if stack:
                    edges.append((index, stack[-1]))
                stack.append(index)
                index += 1
            else:
                stack.pop()
        adj = tree(edges, n)
        if all(code <= encode(v, -1) for v in range(1, n)):
            yield adj


@cache
def rooted_codes(n):
    def multisets(left, least):
        if not left:
            yield ""
            return
        for size in range(1, left + 1):
            for part in rooted_codes(size):
                if part >= least:
                    for tail in multisets(left - size, part):
                        yield part + tail

    return tuple("(" + parts + ")" for parts in multisets(n - 1, ""))
