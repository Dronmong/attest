"""Intended behaviour (the simulated user answers from this)."""
ATTEST_POLICY = {"scope": "rule"}


def run_length(xs: list[int]) -> list[tuple[int, int]]:
    """Run-length encoding of xs."""
    out: list[tuple[int, int]] = []
    i = 0
    while i < len(xs):
        j = i
        while j + 1 < len(xs) and xs[j + 1] == xs[i]:
            j += 1
        out.append((xs[i], j - i + 1))
        i = j + 1
    return out
