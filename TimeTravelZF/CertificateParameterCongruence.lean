import TimeTravelZF.CertificateParameterReplacement

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Parameter.Slot
open Program PRLogic PRA
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
variable {n m d : Nat} {Δ Γ : List (Formula n)} {A B : Formula n} {x y z : Term n}

variable {u v a b : Term n}

theorem mapOneSafe (f : Program 1) {p : Proof Δ (.eq x y)} (hp : safe d p) :
    safe d (mapOne f p) := by
  unfold mapOne
  apply Replacement.safeReplace
  · exact trivial
  intro i
  cases i using Fin.cases with
  | zero => exact hp
  | succ i => exact Fin.elim0 i

theorem mapTwoSafe (f : Program 2) {p : Proof Δ (.eq x y)} {q : Proof Δ (.eq u v)}
    (hp : safe d p) (hq : safe d q) : safe d (mapTwo f p q) := by
  unfold mapTwo
  apply Replacement.safeReplace
  · exact trivial
  intro i
  cases i using Fin.cases with
  | zero => exact hp
  | succ i =>
    cases i using Fin.cases with
    | zero => exact hq
    | succ i => exact Fin.elim0 i

theorem mapThreeSafe (f : Program 3) {p : Proof Δ (.eq x y)} {q : Proof Δ (.eq u v)}
    {r : Proof Δ (.eq a b)} (hp : safe d p) (hq : safe d q) (hr : safe d r) :
    safe d (mapThree f p q r) := by
  unfold mapThree
  apply Replacement.safeReplace
  · exact trivial
  intro i
  cases i using Fin.cases with
  | zero => exact hp
  | succ i =>
    cases i using Fin.cases with
    | zero => exact hq
    | succ i =>
      cases i using Fin.cases with
      | zero => exact hr
      | succ i => exact Fin.elim0 i

end TimeTravelZF.Arithmetic.Certificate.Parameter.Slot
