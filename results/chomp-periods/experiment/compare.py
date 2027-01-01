"""Compare the C scan to literal sets of columns. Run with the scanner's path."""

import subprocess
import sys
from pathlib import Path
from runpy import run_path

if not __debug__:
    raise SystemExit("Run without -O to enable the checks")

build = run_path(str(Path(__file__).resolve().parents[1] / "verify.py"))["build"]


def check(binary, bound):
    result = subprocess.check_output([binary, str(bound), "labels"], text=True)
    summary = next(t for t in result.splitlines() if t.startswith("B="))
    data = {k: int(v) for k, v in (x.split("=") for x in summary.split())}
    reported = {int(x): int(y) for line in result.splitlines() if line[0].isdigit()
                for x, y in [line.split()]}
    f = build(bound, bound)
    # filled[x] is a bit set of actual column numbers, independently of H updates.
    filled = [0] * (bound + 1)
    assigned = {}
    comparisons = ties = inversions = starts = 0
    for r, row in enumerate(f):
        previous = None
        for x in range(r + 1, bound + 1):
            if x in assigned:
                continue
            interval = (1 << x) - (1 << r)
            holes = (interval & ~filled[x]).bit_count()
            if previous is not None:
                comparisons += 1
                ties += previous == holes
                inversions += previous > holes
            previous = holes
        if row[r] <= bound:
            assert row[r] not in assigned
            assigned[row[r]] = r + 1
        for t in range(r, bound + 1):
            x = row[t]
            if x <= bound:
                filled[x] |= 1 << t
            if x == t:
                assert x not in assigned
                assigned[x] = -(r + 1)
                starts += 1
    assert assigned == reported and len(assigned) == bound
    assert (starts, comparisons, ties, inversions) == tuple(
        data[k] for k in ("starts", "comparisons", "ties", "inversions"))
    print(f"Direct comparison through {bound}: {comparisons:,} pairs and {ties:,} ties.")


if __name__ == "__main__":
    for limit in [3, 63, 64, 65, 128, 403, 1850]:
        check(str(Path(sys.argv[1]).resolve()), limit)
