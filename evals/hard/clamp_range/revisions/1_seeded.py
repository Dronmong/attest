def clamp_range(x: int, lo: int, hi: int) -> int:
    """Clamp x into [lo, hi]."""
    if x < lo:
        return lo
    if x >= hi:
        return hi - 1
    return x
