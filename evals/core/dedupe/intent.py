"""Intended behaviour: keep the first occurrence of each value, in the original order."""
ATTEST_POLICY = {"scope": "rule"}


def dedupe(xs: list[int]) -> list[int]:
    seen: list[int] = []
    for x in xs:
        if x not in seen:
            seen.append(x)
    return seen
