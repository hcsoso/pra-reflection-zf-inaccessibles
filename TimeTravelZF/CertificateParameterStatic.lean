import TimeTravelZF.CertificateParameterSafe

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Parameter
open Program PRLogic PRA Scan Assembly
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
variable {n m j k : Nat} {Δ : List (Formula n)} {w x y : Term n}
open Pattern (Slots extend)
open Template
open Walk
open Template.Standard (Stable Admissible renForm increment skip composeSkip)
namespace Slot
variable (slot : Slot n) {σ : Slots n m} {τ : Slots n k} {r : Action n} {c : Nat}

open Coding (node)

mutual
  def peak : {m : Nat} → Program m → Nat
    | _, @Program.comp d _ f gs => max d (max (peak f) (peaks gs))
    | _, .recNat f g => max (peak f) (peak g)
    | _, _ => 0
  def peaks : {m k : Nat} → Arguments m k → Nat
    | _, _, .nil => 0
    | _, _, .cons f fs => max (peak f) (peaks fs)
end

theorem belowRec {d : Nat} {f : Program m} (h : peak f < d) : unmarkedBase d f := by
  cases m with
  | succ => exact trivial
  | zero =>
    match f with
    | @Program.comp q _ f gs =>
      rw [peak] at h
      have ne : q ≠ d := by omega
      simp [unmarkedBase,recTag,ne]
    | .zero _ | .proj _ => exact trivial

mutual
  def unaffected {m : Nat} (f : Program m) (h : peak f < slot.arity) :
      Proof Δ (.eq (.numeral (program f)) (slot.code f)) := by
    match f with
    | .zero _ | .succ | .proj _ => exact .refl _
    | @Program.comp d l f gs =>
      rw [peak] at h
      have lt : d < slot.arity := by omega
      rw [code,ite_eq_right (show ¬slot.marked l d from fun m => (Nat.ne_of_lt lt) m.2)]
      have r := Maximal.pairLiteral (program f) (args gs)
        (unaffected f (by omega)) (unchanged gs (by omega))
      have t := Maximal.pairLiteral d (node (program f) (args gs)) (.refl _) r
      exact Maximal.pairLiteral 3 (node d (node (program f) (args gs))) (.refl _) t
    | .recNat f g =>
      rw [peak] at h
      rw [slot.recCode f g (belowRec (by omega))]
      have t := Maximal.pairLiteral (program f) (program g)
        (unaffected f (by omega)) (unaffected g (by omega))
      exact Maximal.pairLiteral 4 (node (program f) (program g)) (.refl _) t
  def unchanged {m k : Nat} (fs : Arguments m k) (h : peaks fs < slot.arity) :
      Proof Δ (.eq (.numeral (args fs)) (slot.many fs)) := by
    match fs with
    | .nil => exact .refl _
    | .cons f fs =>
      rw [peaks] at h
      exact Maximal.pairLiteral (program f) (args fs)
        (unaffected f (by omega)) (unchanged fs (by omega))
end

def freshFor (L : HistoryInduction.Language) := max (peak L.legal) (peak L.proper) + 1

def Compatible (L : HistoryInduction.Language) :=
  peak L.legal < slot.arity ∧ peak L.proper < slot.arity

theorem fits (L : HistoryInduction.Language) (t : Term n) :
    (Slot.mk (freshFor L) (fun _ => t) (fun _ => .zero)).Compatible L := by
  simp only [Compatible,freshFor]
  omega

end Slot
end TimeTravelZF.Arithmetic.Certificate.Parameter
