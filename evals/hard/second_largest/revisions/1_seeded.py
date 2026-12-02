def second_largest(xs: list[int]) -> int:
    """Second largest value of xs."""
    s = sorted(xs)
    return s[-2]
