"""The intended behaviour, used by the simulated user to answer questions.

The calendar owner wants back-to-back appointments shown as one block.
"""
ATTEST_POLICY = {"scope": "rule"}


def merge_ranges(ranges: list[tuple[int, int]]) -> list[tuple[int, int]]:
    out: list[tuple[int, int]] = []
    for s, e in sorted(ranges):
        if out and s <= out[-1][1]:
            out[-1] = (out[-1][0], max(out[-1][1], e))
        else:
            out.append((s, e))
    return out
