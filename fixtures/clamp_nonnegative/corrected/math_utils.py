def clamp_nonnegative(x: int) -> int:
    """Keep nonnegative integers. Clamp negatives to zero."""
    return 0 if x < 0 else x
