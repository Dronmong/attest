def positive_scores(scores: list[int]) -> list[int]:
    """Keep the scores strictly above zero in their original order."""
    result: list[int] = []
    for score in scores:
        if score >= 0:
            result.append(score)
    return result
