"""Independent checks for the two-color game and the optional gold pile."""

from itertools import product


def require(ok, data):
    if not ok:
        raise ValueError(data)


def value(a, k, red, blue):
    """The unique losing gold count. At most a reds, k total per color move."""
    if not (1 <= a <= k and min(red, blue) >= 0):
        raise ValueError((a, k, red, blue))
    A, B, L = a+1, k+1-a, k+1
    q = min((red+blue)//L, blue//B)
    t, v = red+blue-q*L, blue-q*B
    return min(t, A*v+t % A)


def winning_move(a, k, red, blue, gold):
    """Return the numbers of red, blue and gold to take, or None for a loss."""
    g = value(a, k, red, blue)
    if gold >= g:
        return None if gold == g else (0, 0, gold-g)
    A, B, L = a+1, k+1-a, k+1
    q = min((red+blue)//L, blue//B)
    t, v, c = red+blue-q*L, blue-q*B, gold//A
    if t+c < gold+v:
        return 0, t-gold, 0
    return (t+c-gold-v) % A, v-c, 0


def outcomes(a, k, bound):
    # Solve every square by taking the mex of values from actual moves.
    moves = [(i, j) for i in range(a+1) for j in range(k-i+1) if i+j]
    table = {}
    for x, y in product(range(bound+1), repeat=2):
        children = {(x-i, y-j) for i, j in moves if i <= x and j <= y}
        used = {table[p] for p in children}
        g = next(j for j in range(len(used)+1) if j not in used)
        table[x, y] = g
        require(g == value(a, k, x, y), (a, k, x, y, g))
        yield x, y, g, children, table


def verify():
    boards = targets = cutoff = additions = 0
    for k in range(1, 11):
        for a in range(1, k+1):
            B = k+1-a
            top = (a+1)*B-1
            require(value(a, k, a*B, B-1) == top, (a, k))
            for x, y, g, children, table in outcomes(a, k, 42):
                boards += 1
                require(g <= top, (a, k, x, y, g))
                if x >= a and y >= B:
                    require(g == table[x-a, y-B], (a, k, x, y))
                    additions += 1
                if B >= 2:
                    n, b = divmod(y, B)
                    rem = x-a*B-a*n
                    maximum = b == B-1 and rem >= 0 and rem % (a+1) == 0
                    require((g == top) == maximum, (a, k, x, y, g))
                    cutoff += 1
                for z in range(g+2):
                    move = winning_move(a, k, x, y, z)
                    if z == g:
                        require(move is None, (x, y, z))
                    else:
                        i, j, h = move
                        if h:
                            require(i == j == 0 and 0 < h <= z, move)
                        else:
                            require((x-i, y-j) in children, move)
                        require(table[x-i, y-j] == z-h, (a, k, x, y, z, move))
                        targets += 1
    print(f"Verified {boards:,} nim-values, {additions:,} shifts, {cutoff:,} maximum tests "
          f"and {targets:,} winning moves.")


def direct():
    # Independently solve the game with gold by the normal-play recurrence.
    # No mex or inferred lower-pile outcome is used in the recursion.
    positions = 0
    for k in range(1, 7):
        for a in range(1, k+1):
            win = {}
            for x, y, s in product(range(17), range(17), range((a+1)*(k+1-a)+2)):
                a_color = any(not win[x-i, y-j, s]
                              for i in range(min(a, x)+1)
                              for j in range(min(k-i, y)+1) if i+j)
                win[x, y, s] = a_color or any(not win[x, y, t] for t in range(s))
                require(win[x, y, s] == (s != value(a, k, x, y)), (a, k, x, y, s))
                positions += 1
    print(f"Verified {positions:,} combined positions from the normal-play rules.")


def puzzle():
    require(value(2, 4, 1002, 1025) == 7, "New Year's Eve")
    require(value(2, 4, 6, 2) == 8, "maximum")
    options = {}
    for i, j in product(range(3), range(3)):
        if i+j:
            options[i, j] = value(2, 4, 6-i, 2-j)
    require(set(options.values()) == set(range(8)), options)
    require([options[i, j] for j in range(3) for i in range(3) if i+j] ==
            [7, 6, 4, 3, 5, 0, 2, 1], options)
    print("Checked both puzzles and all eight color options from (6, 2).")


if __name__ == "__main__":
    puzzle()
    verify()
    direct()
