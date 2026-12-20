import TimeTravelZF.CertificateShallowTest

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Parameter
open Program PRLogic PRA
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open TreeScan TreeScan.Travel
variable {n m : Nat} {Δ : List (Formula n)} {slot : Slot 2}

namespace ArithmeticRow

/-- Count arguments at term nodes. This never inspects a program body. -/
def applicationWidth : Term m → Nat
  | .var _ => 0
  | @Term.app _ j _ xs => max j (Slot.maximum (fun i => applicationWidth (xs i)))

theorem narrowOfWidth (t : Term m) (h : applicationWidth t ≤ 3) : narrow t := by
  match t with
  | .var i => exact trivial
  | .app f xs =>
    rw [applicationWidth] at h
    rw [narrow]
    refine ⟨(Nat.max_le.mp h).1,fun i => narrowOfWidth (xs i) ?_⟩
    exact Nat.le_trans (Slot.below (fun j => applicationWidth (xs j)) i) (Nat.max_le.mp h).2

end ArithmeticRow

namespace Gates
open ArithmeticRow

def width : Formula m → Nat
  | .falsum => 0
  | .eq x y => max (applicationWidth x) (applicationWidth y)
  | .imp A B | .conj A B => max (width A) (width B)
  | .all _ | .ex _ => 4

theorem shallowOfWidth (A : Formula m) (h : width A ≤ 3) : shallow A := by
  match A with
  | .falsum => exact trivial
  | .eq x y =>
    rw [width] at h
    exact ⟨narrowOfWidth x (Nat.max_le.mp h).1,narrowOfWidth y (Nat.max_le.mp h).2⟩
  | .conj A B | .imp A B =>
    rw [width] at h
    exact ⟨shallowOfWidth A (Nat.max_le.mp h).1,shallowOfWidth B (Nat.max_le.mp h).2⟩
  | .ex _ | .all _ => exact False.elim ((by decide : ¬4 ≤ 3) h)

end Gates
end TimeTravelZF.Arithmetic.Certificate.Parameter
