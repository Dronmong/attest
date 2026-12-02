def bucket(x: int, width: int) -> int:
    """Bucket index of x."""
    if x >= 0:
        return x // width
    return -((-x) // width)
