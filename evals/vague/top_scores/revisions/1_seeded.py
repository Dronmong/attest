def top_scores(xs: list[int], k: int) -> list[int]:
    """The top k scores."""
    s = sorted(xs)
    return s[len(s) - k:]
