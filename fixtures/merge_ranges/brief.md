# Task: merge_ranges

Add `merge_ranges(ranges: list[tuple[int, int]]) -> list[tuple[int, int]]` to `ranges.py`.

Each input range `(start, end)` is a half-open integer range `[start, end)` with `start < end`.
Normalize the list for the appointment calendar: the result must cover exactly the same
integers as the input, sorted by start, with no overlapping ranges.
