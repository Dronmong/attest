def insert_position(xs: list[int], target: int) -> int:
    """Given a sorted list, return the leftmost index where target
    could be inserted so the list stays sorted."""
    lo, hi = 0, len(xs) - 1
    while lo < hi:
        mid = (lo + hi) // 2
        if xs[mid] < target:
            lo = mid + 1
        else:
            hi = mid
    return lo
