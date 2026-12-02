def dedupe(xs: list[int]) -> list[int]:
    """Remove duplicate values from xs, keeping first occurrences in order."""
    out: list[int] = []
    for x in xs:
        if x not in out:
            out.append(x)
    return out
