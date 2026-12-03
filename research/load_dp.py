"""Maximize the upward-rounded split load over all positive block profiles."""
from functools import lru_cache
from math import comb

SCALE = 1_000_000


def weight(size):
    return 11 if size <= 2 else 12 if size == 3 else 14


def mass(size):
    return (size - 1) * weight(size)


def maximum(n, j):
    if not 1 <= j < n:
        raise ValueError("require 1 <= j < n")
    excess = n - (j + 1)

    # For a size 1+a, the excess mass over 11*a lies in [0, 3*a].
    # Condition on total excess mass so that each adjacent-pair score is local.
    def extra(a):
        return mass(1 + a) - 11 * a

    best = None
    for budget in range(3 * excess + 1):
        total = 11 * excess + budget

        @lru_cache(None)
        def score(a, b):
            x, y = a + 1, b + 1
            denominator = comb(x + y, x) * (total - mass(x) - mass(y) + mass(x + y))
            assert denominator > 0
            return (SCALE * weight(x + y) + denominator - 1) // denominator

        @lru_cache(None)
        def suffix(left, remaining, slack, prev):
            if not 0 <= slack <= 3 * remaining:
                return None
            if left == 0:
                return 0 if remaining == slack == 0 else None
            top = None
            for a in range(remaining + 1):
                tail = suffix(left - 1, remaining - a, slack - extra(a), a)
                if tail is not None:
                    value = tail + (score(prev, a) if prev is not None else 0)
                    top = value if top is None else max(top, value)
            return top

        value = suffix(j + 1, excess, budget, None)
        if value is not None:
            best = value if best is None else max(best, value)
        suffix.cache_clear()
        score.cache_clear()
    assert best is not None
    return best


if __name__ == "__main__":
    for n, j, expected in [(20, 14, 987742), (31, 22, 1009194), (33, 23, 933833)]:
        result = maximum(n, j)
        print(f"n={n} j={j} maximum={result}", flush=True)
        if result != expected:
            raise SystemExit(f"expected {expected}, got {result}")
