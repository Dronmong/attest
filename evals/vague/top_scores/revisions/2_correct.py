def top_scores(xs: list[int], k: int) -> list[int]:
    """The k highest scores, highest first (a leaderboard)."""
    s = sorted(xs)
    out: list[int] = []
    i = len(s) - 1
    while len(out) < k:
        out.append(s[i])
        i -= 1
    return out
