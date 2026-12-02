def dedupe(xs: list[int]) -> list[int]:
    """Remove duplicate values from xs."""
    return sorted(set(xs))
