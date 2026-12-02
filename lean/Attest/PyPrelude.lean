/-
  Attest.PyPrelude: Python semantics that differ from Lean's defaults.
  Every definition here is differentially tested against CPython
  (tests/test_prelude_differential.py).
-/
namespace Attest

/-- Python exceptions the supported subset can raise. -/
inductive PyError where
  | indexError
  | zeroDivisionError
  | valueError
  | assertionError
  deriving Repr, BEq, DecidableEq, Inhabited

def PyError.name : PyError → String
  | .indexError => "IndexError"
  | .zeroDivisionError => "ZeroDivisionError"
  | .valueError => "ValueError"
  | .assertionError => "AssertionError"

/-- Python `xs[i]`: negative indices count from the end; out of range raises `IndexError`. -/
def py_getitem {α : Type} (xs : List α) (i : Int) : Except PyError α :=
  let j : Int := if i < 0 then i + xs.length else i
  if j < 0 then .error .indexError
  else match xs[j.toNat]? with
    | some v => .ok v
    | none => .error .indexError

/-- Python `a // b` (floor division); `b = 0` raises `ZeroDivisionError`. -/
def py_floordiv (a b : Int) : Except PyError Int :=
  if b = 0 then .error .zeroDivisionError else .ok (Int.fdiv a b)

/-- Python `a % b` (sign follows the divisor); `b = 0` raises `ZeroDivisionError`. -/
def py_mod (a b : Int) : Except PyError Int :=
  if b = 0 then .error .zeroDivisionError else .ok (Int.fmod a b)

/-- Python `abs` on integers. -/
def py_abs (a : Int) : Int := if a < 0 then -a else a

/-- Python `len`, as a Python `int`. -/
def py_len {α : Type} (xs : List α) : Int := xs.length

/-- Does a Python execution result satisfy a postcondition?
    A raised exception never satisfies a postcondition. -/
def PyResult.sat {α : Type} (m : Except PyError α) (p : α → Bool) : Bool :=
  match m with
  | .ok a => p a
  | .error _ => false

@[simp] theorem PyResult.sat_ok {α : Type} (a : α) (p : α → Bool) :
    PyResult.sat (.ok a) p = p a := rfl

@[simp] theorem PyResult.sat_error {α : Type} (e : PyError) (p : α → Bool) :
    PyResult.sat (.error e : Except PyError α) p = false := rfl

theorem py_getitem_of_bounds {α : Type} (xs : List α) (i : Int)
    (h0 : 0 ≤ i) (h1 : i < xs.length) :
    py_getitem xs i = .ok (xs[i.toNat]'(by omega)) := by
  unfold py_getitem
  have hn : ¬ i < 0 := by omega
  simp only [hn, ite_false]
  rw [List.getElem?_eq_getElem (by omega)]

@[simp] theorem py_abs_eq (a : Int) : py_abs a = if a < 0 then -a else a := rfl
@[simp] theorem py_len_eq {α : Type} (xs : List α) : py_len xs = (xs.length : Int) := rfl

/-- Python `xs[i] = v` on a local list: negative indices count from the end; out of range raises. -/
def py_setitem {α : Type} (xs : List α) (i : Int) (v : α) : Except PyError (List α) :=
  let j : Int := if i < 0 then i + xs.length else i
  if j < 0 ∨ j ≥ xs.length then .error .indexError else .ok (xs.set j.toNat v)

/-- Python's normalisation of a slice bound against a length `n` (negative counts from the end, clamped). -/
def py_slice_bound (n i : Int) : Int := if i < 0 then max 0 (i + n) else min i n

/-- Python `xs[a:b]` (step 1); `none` is an omitted bound. -/
def py_slice {α : Type} (xs : List α) (a b : Option Int) : List α :=
  let n : Int := xs.length
  let s : Int := match a with | none => 0 | some i => py_slice_bound n i
  let e : Int := match b with | none => n | some i => py_slice_bound n i
  (xs.drop s.toNat).take (e - s).toNat

/-- Python `enumerate(xs)` as a list of (index, element) pairs. -/
def py_enumerate {α : Type} (xs : List α) : List (Int × α) :=
  ((List.range xs.length).map (fun (i : Nat) => (i : Int))).zip xs

/-- Python's lexicographic `<=` on pairs of ints (used by `sorted`). -/
def py_le_pair (a b : Int × Int) : Bool := decide (a.1 < b.1 ∨ (a.1 = b.1 ∧ a.2 ≤ b.2))

theorem py_setitem_of_bounds {α : Type} (xs : List α) (i : Int) (v : α)
    (h0 : 0 ≤ i) (h1 : i < xs.length) : py_setitem xs i v = .ok (xs.set i.toNat v) := by
  unfold py_setitem
  have hn : ¬ i < 0 := by omega
  have h2 : ¬ (i ≥ (xs.length : Int)) := by omega
  simp only [hn, ite_false, false_or, h2]

end Attest
