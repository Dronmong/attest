"""The intended behaviour, used by the simulated user to answer questions."""
ATTEST_POLICY = {"scope": "rule"}


def clamp_nonnegative(x: int) -> int:
    return x if x >= 0 else 0
