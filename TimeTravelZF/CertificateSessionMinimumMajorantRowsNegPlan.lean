import TimeTravelZF.CertificateSessionMinimumMajorantRowsRec

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Majorant.NegLift
open Coding Aux.Replay.Numeric PRLogic PRA

def tag : Aux.F → Nat
  | .eq .. => 0
  | .mem .. => 1
  | .prec .. => 2
  | .roof .. => 3
  | .bank .. => 4
  | .row .. => 5
  | .numEq .. => 6
  | .lt .. => 7
  | .neg .. => 8
  | .conj .. => 9
  | .ex .. => 10
  | .exN .. => 11

structure Plan (V : Type) where
  cost : V → Nat
  l : V → V
  r : V → V
  neg : V → V
  obj : V → V
  num : V → V
  grows : ∀ v : Aux.F → V, Below (fun A => cost (v A)) →
    Below (fun A => cost (l (v A))) ∧ Below (fun A => cost (r (v A))) ∧
    Below (fun A => cost (neg (v A))) ∧ Below (fun A => cost (obj (v A))) ∧ Below (fun A => cost (num (v A)))

variable {V : Type} {n : Nat}

abbrev Syntax (u : Aux.F → Aux.F) := Below (fun A => formulaCode (u A))
abbrev Family (V : Type) (n : Nat) := Aux.F → (Nat → Aux.Num) → V → Formula n

structure Rules (P : Plan V) (X : Family V n) : Prop where
  atom : ∀ j, j < 8 → ∀ (u : Aux.F → Aux.F) (σ : Aux.F → Nat → Aux.Num) (v : Aux.F → V),
    (∀ A, tag (u A) = j) → Syntax u → Syntax (fun A => (u A).substN (σ A)) →
    Below (fun A => P.cost (v A)) → Der (fun A => X (u A) (σ A) (v A))
  conj : ∀ (u w : Aux.F → Aux.F) (σ : Aux.F → Nat → Aux.Num) (v : Aux.F → V),
    Syntax u → Syntax (fun A => (u A).substN (σ A)) →
    Syntax w → Syntax (fun A => (w A).substN (σ A)) → Below (fun A => P.cost (v A)) →
    Der (fun A => X (u A) (σ A) (P.l (v A))) → Der (fun A => X (w A) (σ A) (P.r (v A))) →
    Der (fun A => X (.conj (u A) (w A)) (σ A) (v A))
  neg : ∀ (u : Aux.F → Aux.F) (σ : Aux.F → Nat → Aux.Num) (v : Aux.F → V),
    Syntax u → Syntax (fun A => (u A).substN (σ A)) → Below (fun A => P.cost (v A)) →
    Der (fun A => X (u A) (σ A) (P.neg (v A))) →
    Der (fun A => X (.neg (u A)) (σ A) (v A))
  obj : ∀ (u : Aux.F → Aux.F) (σ : Aux.F → Nat → Aux.Num) (v : Aux.F → V),
    Syntax u → Syntax (fun A => (u A).substN (σ A)) → Below (fun A => P.cost (v A)) →
    Der (fun A => X (u A) (σ A) (P.obj (v A))) →
    Der (fun A => X (.ex (u A)) (σ A) (v A))
  num : ∀ (u : Aux.F → Aux.F) (σ : Aux.F → Nat → Aux.Num) (v : Aux.F → V),
    Syntax u → Syntax (fun A => (u A).substN (Aux.under (σ A))) → Below (fun A => P.cost (v A)) →
    Der (fun A => X (u A) (Aux.under (σ A)) (P.num (v A))) →
    Der (fun A => X (.exN (u A)) (σ A) (v A))

end TimeTravelZF.Arithmetic.Certificate.Majorant.NegLift
