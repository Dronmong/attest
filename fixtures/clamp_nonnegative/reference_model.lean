/-- Hand-written reference model of the corrected `clamp_nonnegative`. -/
def model (x : Int) : Except PyError Int :=
  .ok (if x < 0 then 0 else x)
