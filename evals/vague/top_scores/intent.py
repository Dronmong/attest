"""What the developer actually wants (the simulated user answers from this)."""
ATTEST_POLICY = {"scope": "rule"}


def top_scores(xs: list[int], k: int) -> list[int]:
    """The k highest scores, highest first (a leaderboard)."""
    s = sorted(xs)
    out: list[int] = []
    i = len(s) - 1
    while len(out) < k:
        out.append(s[i])
        i -= 1
    return out
