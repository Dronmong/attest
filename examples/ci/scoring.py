from scoring_rules import positive_scores


def count_positive(scores: list[int]) -> int:
    """Count the scores strictly above zero."""
    return len(positive_scores(scores))
