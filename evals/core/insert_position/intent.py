"""Intended: Python's bisect_left."""
import bisect

ATTEST_POLICY = {"scope": "rule"}


def insert_position(xs: list[int], target: int) -> int:
    return bisect.bisect_left(xs, target)
