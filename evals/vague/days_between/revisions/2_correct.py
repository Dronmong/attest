def days_between(a: int, b: int) -> int:
    """Number of days between a and b, regardless of order (never negative)."""
    return abs(b - a)
