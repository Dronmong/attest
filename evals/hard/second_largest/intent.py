"""Intended behaviour (the simulated user answers from this)."""
ATTEST_POLICY = {"scope": "rule"}


def second_largest(xs: list[int]) -> int:
    """Second largest distinct value of xs."""
    top = max(xs)
    best = min(xs)
    for x in xs:
        if x < top and x > best:
            best = x
    return best
