import TimeTravelZF.CertificateEquationRec

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Template.Standard
open Program PRLogic PRA Scan Assembly Walk
open Pattern (Slots extend expr)
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
variable {n m k : Nat} {Δ : List (Formula n)} {w t : Term n}
variable {σ : Slots n m} {τ : Slots n k} {r : Action n} {c : Nat}

def localEq {A : Formula m} (Δ : List (Formula n)) (σ : Slots n m) (h : Equation A) :
    LocalEquation (language n) Δ σ (equation h) A := by
  match h with
  | .zero xs =>
    exact (Unfold.zero _ (Unfold.tuple (σ 0) xs)).eqTrans (zero σ).symmEq
  | .proj i xs => exact Unfold.project (fun j => expr (σ 0) (xs j)) i
  | .comp f gs xs => exact Unfold.compose (σ 0) xs f gs
  | .recZero p s xs => exact Unfold.recZero (σ 0) xs p s
  | .recSucc p s xs t => exact Unfold.recSucc (σ 0) xs t p s

def discharge (Δ : List (Formula n)) {m : Nat} (σ : Slots n m)
    {Γ : List (Formula m)} {A : Formula m} (h : Proof Γ A) :
    Needs (language n) Δ σ h := by
  match h with
  | .logical _ => exact ()
  | .equation e => exact localEq Δ σ e
  | .impIntro h => exact discharge Δ σ h
  | .impElim h r => exact (discharge Δ σ h,discharge Δ σ r)
  | .absurd h => exact discharge Δ σ h
  | .peirce => exact ()
  | .conjIntro h r => exact (discharge Δ σ h,discharge Δ σ r)
  | .conjLeft h => exact discharge Δ σ h
  | .conjRight h => exact discharge Δ σ h
  | .allIntro h => exact discharge Δ (extend σ) h
  | .allElim _ h => exact discharge Δ σ h
  | .exIntro _ h => exact discharge Δ σ h
  | .exElim h r => exact (discharge Δ σ h,discharge Δ (extend σ) r)
  | .refl _ => exact ()
  | .replace _ h r => exact (discharge Δ σ h,discharge Δ σ r)
  | .succNotZero _ => exact ()
  | .succInj _ _ => exact ()
  | .induction _ _ h r => exact (discharge Δ σ h,discharge Δ (extend σ) r)

def reuse (v : Admissible Δ σ w) (G : Ambient Δ w) {Γ : List (Formula m)}
    {A : Formula m} (h : Proof Γ A) :
    Output (language n) σ G Γ A :=
  compile v G h (discharge Δ σ h)

def noSlots : Slots n 0 := fun _ => Fin.elim0
def vacant (Δ : List (Formula n)) (w : Term n) : Admissible Δ noSlots w where
  valid _ i := Fin.elim0 i
  stable := ⟨fun _ _ _ i => Fin.elim0 i,fun _ _ _ i => Fin.elim0 i⟩

def closed (G : Ambient Δ w) {A : Formula 0} (h : Proof [] A) :
    Row Δ w (G.tail 0) (form noSlots A) :=
  reuse (vacant Δ w) G h

end TimeTravelZF.Arithmetic.Certificate.Template.Standard
