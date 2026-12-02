/-
  Attest.Vocab: named, executable predicates for writing contracts.
  Every predicate is Bool-valued so the same text serves as the test oracle
  and as the proof statement.
-/
namespace Attest

/-- `xs` is sorted in non-decreasing order. -/
def isSorted (xs : List Int) : Bool := decide (xs.Pairwise (· ≤ ·))

/-- `xs` is sorted in strictly increasing order. -/
def isStrictlySorted (xs : List Int) : Bool := decide (xs.Pairwise (· < ·))

/-- Every element of `xs` at a position before `r` satisfies `p`. -/
def allBefore {α : Type} (xs : List α) (r : Int) (p : α → Bool) : Bool :=
  (xs.take r.toNat).all p

/-- Every element of `xs` at position `r` or later satisfies `p`. -/
def allFrom {α : Type} (xs : List α) (r : Int) (p : α → Bool) : Bool :=
  (xs.drop r.toNat).all p

/-- `0 ≤ i ≤ len xs`: `i` is a valid insertion position in `xs`. -/
def isInsertionIndex {α : Type} (xs : List α) (i : Int) : Bool :=
  decide (0 ≤ i ∧ i ≤ xs.length)

/-- `0 ≤ i < len xs`: `i` is a valid index into `xs`. -/
def isIndex {α : Type} (xs : List α) (i : Int) : Bool :=
  decide (0 ≤ i ∧ i < xs.length)

/-- Number of occurrences of `a` in `xs`. -/
def countOf (xs : List Int) (a : Int) : Int := (xs.count a : Int)

/-- `ys` is a rearrangement of `xs`. -/
def isPermOf (xs ys : List Int) : Bool := xs.all (fun a => xs.count a == ys.count a) && ys.all (fun a => xs.count a == ys.count a)

/-- No element of `xs` appears twice. -/
def noDuplicates (xs : List Int) : Bool := decide xs.Nodup

/-- `v` lies in some half-open range `[s, e)` of `rs`. -/
def covered (rs : List (Int × Int)) (v : Int) : Bool := rs.any (fun r => decide (r.1 ≤ v ∧ v < r.2))

/-- All endpoints mentioned by two range lists (the only points where coverage can change). -/
def rangePoints (rs ss : List (Int × Int)) : List Int :=
  (rs ++ ss).foldr (fun r acc => r.1 :: (r.2 - 1) :: r.2 :: acc) []

/-- Two lists of half-open ranges cover exactly the same integers.
    Checked at every endpoint and just inside it, which decides equality of coverage. -/
def sameCoverage (rs ss : List (Int × Int)) : Bool :=
  (rangePoints rs ss).all (fun v => covered rs v == covered ss v)

/-- Every range `[s, e)` in `rs` is non-empty. -/
def allNonEmpty (rs : List (Int × Int)) : Bool := rs.all (fun r => decide (r.1 < r.2))

/-- Ranges are sorted by start and pairwise non-overlapping (touching allowed). -/
def sortedDisjoint (rs : List (Int × Int)) : Bool :=
  decide (rs.Pairwise (fun a b => a.2 ≤ b.1))

/-- Ranges are sorted, disjoint, and no two of them touch. -/
def sortedSeparated (rs : List (Int × Int)) : Bool :=
  decide (rs.Pairwise (fun a b => a.2 < b.1))

end Attest
