def normalize(xs: list[int]) -> list[int]:
    """Shift readings so they start from zero."""
    if not xs:
        return []
    base = xs[0]
    return [x - base for x in xs]
