/* Optional cross-check for the two deletion tests. Include after mask().
   For each x store a bit per earlier start p < x whose row used x. */
static void record_history(int p, int limit, int words,
                           const U *seen, const U *seeds, U *history) {
    for (int w = p / 64; w < words; ++w) {
        U values = seen[w] & ~seeds[w];
        while (values) {
            int x = 64 * w + __builtin_ctzll(values);
            if (p < x && x <= limit)
                history[(size_t)x * words + p / 64] |= mask(p);
            values &= values - 1;
        }
    }
}

/* Verify the zero-based index of each new row in the increasing list
   after deleting the previous starts. Compare jump sizes and skipped rows. */
static int check_deletion(int limit, int words, const int *state, const U *history) {
    U *deleted = calloc(words, sizeof(U));
    if (!deleted) return 3;
    int rank = 0, prev = 0, last_hits = 0, last_row = 0;
    int skipped_max = 0, singles = 0, skipped_many = 0;
    int rises = 0, flat = 0, falls = 0, reverse = 0;
    for (int x = 1; x <= limit; ++x) {
        if (state[x] >= 0) continue;
        ++rank;
        int row = -state[x] - 1;
        int earlier = 0, hits = 0, skipped = 0;
        const U *cur = history + (size_t)x * words;
        const U *old = history + (size_t)prev * words;
        for (int w = 0; w <= row / 64; ++w) {
            U below = w < row / 64 ? ~(U)0 : mask(row) - 1;
            earlier += __builtin_popcountll(deleted[w] & below);
        }
        for (int w = 0; w <= x / 64; ++w) {
            hits += __builtin_popcountll(cur[w]);
            if (w <= prev / 64) {
                U below = w < prev / 64 ? ~(U)0 : mask(prev) - 1;
                skipped += __builtin_popcountll(cur[w] & ~old[w] & below);
            }
        }
        if (row - earlier + hits != rank || (deleted[row / 64] & mask(row))) {
            printf("INDEX FAILURE width=%d rank=%d row=%d hits=%d\n", x, rank, row, hits);
            return 21;
        }
        if (prev) {
            int jump = hits - last_hits;
            if ((jump >= 2) != (row < last_row) || (jump >= 2 && skipped < 2)) {
                printf("TEST FAILURE previous=%d width=%d jump=%d skipped=%d\n",
                       prev, x, jump, skipped);
                return 22;
            }
            if (jump >= 2) ++reverse;
            else if (jump == 1) ++rises;
            else if (jump == 0) ++flat;
            else ++falls;
            if (skipped == 1) ++singles;
            if (skipped >= 2) ++skipped_many;
            if (skipped > skipped_max) {
                skipped_max = skipped;
                printf("New high for skipped rows: x=%d y=%d count=%d\n", prev, x, skipped);
            }
        }
        deleted[row / 64] |= mask(row);
        prev = x;
        last_hits = hits;
        last_row = row;
    }
    printf("Verified %d row indices. Hit changes: +1=%d unchanged=%d negative=%d >=2=%d\n",
           rank, rises, flat, falls, reverse);
    printf("Pairs with one skipped row=%d several=%d maximum=%d\n",
           singles, skipped_many, skipped_max);
    return 0;
}
