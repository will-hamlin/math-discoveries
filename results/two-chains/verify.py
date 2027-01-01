"""Independent finite poset check. No formula is used in the game recursion."""
from functools import cache


LIMIT = 48


def require(ok, *data):
    if not ok:
        raise AssertionError(data)


def game(cut):
    # Use successor edges only. Number vertices from zero on each chain.
    size = LIMIT + 4
    cones = [1 << i for i in range(2 * size)]
    for start in (0, size):
        for i in range(start, start + size - 1):
            cones[i] |= 1 << (i + 1)
    if cut is not None:
        cones[size + cut] |= 1 << cut
    for i, above in enumerate(cones):
        for j, row in enumerate(cones):
            if row & (1 << i):
                cones[j] |= above

    def detected(s):
        return cut is not None and s >= cut // 4

    for i in range(size):
        for j in range(size):
            cross = bool(cones[size + j] & (1 << i))
            require(cross == (detected(i // 4) and not detected(max(j - 1, 0) // 4)),
                    "comparison", cut, i, j)

    def board(m, n):
        full = (1 << len(cones)) - 1
        return full & ~(cones[m] | cones[size + n])

    @cache
    def value(mask):
        seen = set()
        rest = mask
        while rest:
            bit = rest & -rest
            rest -= bit
            seen.add(value(mask & ~cones[bit.bit_length() - 1]))
        k = 0
        while k in seen:
            k += 1
        return k

    # Independently compute win/loss by playing the enlarged poset.
    # The three extra vertices make one more chain, with no cross edges.
    start = len(cones)
    all_cones = cones + [7 << start, 6 << start, 4 << start]

    @cache
    def losing(mask):
        rest = mask
        while rest:
            bit = rest & -rest
            rest -= bit
            if losing(mask & ~all_cones[bit.bit_length() - 1]):
                return False
        return True

    zeros, threes, delta = set(), set(), []
    for m in range(LIMIT + 1):
        answers = [[] for _ in range(4)]
        for n in range(size):
            mask = board(m, n)
            k = value(mask)
            for a in range(4):
                board_with_pile = mask | (((1 << a) - 1) << start)
                require(losing(board_with_pile) == (k == a), "extra pile", cut, m, n, a)
            if k < 4:
                answers[k].append(n)
        if cut is None or m < cut:
            expected = [m ^ k for k in range(4)]
        else:
            expected = [cut] + [1 + (m ^ (k - 1)) for k in range(1, 4)]
        require(answers == [[a] for a in expected], "formula", cut, m, answers)
        zeros.add(board(m, answers[0][0]))
        threes.add(board(m, answers[3][0]))
        delta.append(answers[3][0] - m)
    require(len(zeros) == (LIMIT if cut is None else cut) + 1, "distinct zeros", cut)
    require(len(threes) == LIMIT + 1, "distinct threes", cut)
    # Two full periods and enough extra data for each tested shift.
    start = cut or 0
    for p in range(1, 9):
        for b in range(start + 1):
            works = all(delta[m] == delta[m + p] for m in range(b, start + 8))
            require(works == (p % 4 == 0 and b >= start), "start", cut, b, p)
    if cut is not None:
        require(delta[cut - 1] == -3 and -3 not in delta[cut:], "last defect", cut)
    return value.cache_info().currsize


def main():
    cuts = [None, *range(4, LIMIT - 15, 4)]
    boards = sum(game(cut) for cut in cuts)
    print(f"{len(cuts)} posets, {len(cuts) * (LIMIT + 1) * (LIMIT + 4):,} index pairs, "
          f"{boards:,} distinct boards counted separately per poset.")
    print("Verified levels 0 through 3, direct win/loss with an extra pile,")
    print("the comparison rule and the finite shift tests.")


if __name__ == "__main__":
    main()
