"""Intended behaviour (the simulated user answers from this)."""
ATTEST_POLICY = {"scope": "rule"}


def count_below(xs: list[int], t: int) -> int:
    """Number of elements of sorted xs strictly below t."""
    lo, hi = 0, len(xs)
    while lo < hi:
        mid = (lo + hi) // 2
        if xs[mid] < t:
            lo = mid + 1
        else:
            hi = mid
    return lo
