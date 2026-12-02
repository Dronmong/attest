def normalize(xs: list[int]) -> list[int]:
    """Shift readings so the smallest is zero (no reading ever goes negative)."""
    if not xs:
        return []
    base = min(xs)
    return [x - base for x in xs]
