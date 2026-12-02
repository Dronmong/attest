def find_index(xs: list[int], v: int) -> int:
    """Index of the LAST occurrence of v in xs (the newest entry); -1 if absent."""
    for i in range(len(xs) - 1, -1, -1):
        if xs[i] == v:
            return i
    return -1
