def chunk_sums(xs: list[int], size: int) -> list[int]:
    """Sums of consecutive chunks of xs."""
    out: list[int] = []
    for start in range(0, len(xs) - size + 1, size):
        out.append(sum(xs[start:start + size]))
    return out
