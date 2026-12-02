def window_pairs(xs: list[int]) -> list[tuple[int, int]]:
    if len(xs) == 0:
        return []
    if len(xs) == 1:
        return [(xs[0], 0)]
    pairs: list[tuple[int, int]] = []
    for i in range(len(xs) - 1):
        pairs.append((xs[i], xs[i + 1]))
    return pairs
