# Historical verification replay

Contracts were written retrospectively. Fixed revisions used the built-in Lean tactic ladder or supplied tactics where indicated.

| Task | Historical witness | Fixed Python passed | Fixed translation | Fixed Lean clauses | Held-out misses |
|---|---|---|---|---|---|
| [window_pairs](https://github.com/more-itertools/more-itertools/pull/645) | `[[]]` → `[[0, 0]]` | L2 120/120, L3 2801/2801 | 2907/2907 | c_empty proved (supplied tactics), c_single proved (supplied tactics), c_order proved (supplied tactics) | 0/3 (0 unscored) |
