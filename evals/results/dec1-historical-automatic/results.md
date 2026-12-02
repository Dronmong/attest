# Historical verification replay

Contracts were written retrospectively. Fixed revisions used automatic proof search without supplied tactics.

| Task | Historical witness | Fixed Python passed | Fixed translation | Fixed Lean clauses | Held-out misses |
|---|---|---|---|---|---|
| [window_pairs](https://github.com/more-itertools/more-itertools/pull/645) | `[[]]` → `[[0, 0]]` | L2 120/120, L3 2801/2801 | 2907/2907 | c_empty proved (automatic loop induction), c_single proved (automatic loop induction), c_order proved (automatic loop induction) | 0/3 (0 unscored) |
