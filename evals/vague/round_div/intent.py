"""What the developer actually wants (the simulated user answers from this)."""
ATTEST_POLICY = {"scope": "rule"}


def round_div(num: int, den: int) -> int:
    """num / den rounded to the nearest integer, halves rounded away from zero (as in accounting)."""
    q = abs(num) // den
    r = abs(num) - q * den
    if 2 * r >= den:
        q += 1
    return q if num >= 0 else -q
