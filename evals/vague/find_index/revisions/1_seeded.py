def find_index(xs: list[int], v: int) -> int:
    """Find v in xs; -1 if absent."""
    for i in range(len(xs)):
        if xs[i] == v:
            return i
    return -1
