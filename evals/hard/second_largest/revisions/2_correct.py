def second_largest(xs: list[int]) -> int:
    """Second largest distinct value of xs."""
    top = max(xs)
    best = min(xs)
    for x in xs:
        if x < top and x > best:
            best = x
    return best
