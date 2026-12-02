"""Intended behaviour (the simulated user answers from this)."""
ATTEST_POLICY = {"scope": "rule"}


def chunk_sums(xs: list[int], size: int) -> list[int]:
    """Sums of consecutive chunks of xs."""
    out: list[int] = []
    i = 0
    while i < len(xs):
        out.append(sum(xs[i:i + size]))
        i += size
    return out
