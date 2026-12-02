def round_div(num: int, den: int) -> int:
    """num / den rounded to the nearest integer."""
    return (2 * num + den) // (2 * den)
