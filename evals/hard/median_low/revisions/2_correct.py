def median_low(xs: list[int]) -> int:
    """Median of xs; for even length, the lower middle value."""
    s = sorted(xs)
    return s[(len(s) - 1) // 2]
