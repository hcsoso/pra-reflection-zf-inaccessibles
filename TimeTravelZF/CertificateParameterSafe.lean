import TimeTravelZF.CertificateParameterNumerals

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

def safeEq (d : Nat) {A : Formula m} (e : Equation A) : Prop :=
  match e with
  | .comp (m := q) (n := l) _ _ _ => ¬ (l = 3 ∧ q = d)
  | .recZero p _ _ => unmarkedBase d p
  | .recSucc p _ _ _ => unmarkedBase d p
  | _ => True

def safe (d : Nat) : {m : Nat} → {Γ : List (Formula m)} → {A : Formula m} → Proof Γ A → Prop
  | _, _, _, .logical _ => True
  | _, _, _, .equation e => safeEq d e
  | _, _, _, .impIntro h => safe d h
  | _, _, _, .impElim h r => safe d h ∧ safe d r
  | _, _, _, .absurd h => safe d h
  | _, _, _, .peirce => True
  | _, _, _, .conjIntro h r => safe d h ∧ safe d r
  | _, _, _, .conjLeft h => safe d h
  | _, _, _, .conjRight h => safe d h
  | _, _, _, .allIntro h => safe d h
  | _, _, _, .allElim _ h => safe d h
  | _, _, _, .exIntro _ h => safe d h
  | _, _, _, .exElim h r => safe d h ∧ safe d r
  | _, _, _, .refl _ => True
  | _, _, _, .replace _ h r => safe d h ∧ safe d r
  | _, _, _, .succNotZero _ => True
  | _, _, _, .succInj _ _ => True
  | _, _, _, .induction _ _ h r => safe d h ∧ safe d r

def localEq {A : Formula m} (Δ : List (Formula n)) (σ : Slots n m) (h : Equation A) :
    safeEq slot.arity h → LocalEquation slot.language Δ σ (equation h) A := by
  match h with
  | .zero xs =>
    exact fun _ => (Unfold.zero _ (slot.tuple (σ 0) xs)).eqTrans (Standard.zero σ).symmEq
  | .proj i xs => exact fun _ => Unfold.project (fun j => slot.expr (σ 0) (xs j)) i
  | .comp f gs xs => exact slot.composeEq (σ 0) xs f gs
  | .recZero p s xs => exact slot.recZeroEq (σ 0) xs p s
  | .recSucc p s xs t => exact slot.recSuccEq (σ 0) xs t p s

def discharge (Δ : List (Formula n)) {m : Nat} (σ : Slots n m)
    {Γ : List (Formula m)} {A : Formula m} (h : Proof Γ A) :
    safe slot.arity h → Needs slot.language Δ σ h := by
  match h with
  | .logical _ => exact fun _ => ()
  | .equation e => exact fun ok => slot.localEq Δ σ e ok
  | .impIntro h => exact fun ok => discharge Δ σ h ok
  | .impElim h r => exact fun ok => (discharge Δ σ h ok.1,discharge Δ σ r ok.2)
  | .absurd h => exact fun ok => discharge Δ σ h ok
  | .peirce => exact fun _ => ()
  | .conjIntro h r => exact fun ok => (discharge Δ σ h ok.1,discharge Δ σ r ok.2)
  | .conjLeft h => exact fun ok => discharge Δ σ h ok
  | .conjRight h => exact fun ok => discharge Δ σ h ok
  | .allIntro h => exact fun ok => discharge Δ (extend σ) h ok
  | .allElim _ h => exact fun ok => discharge Δ σ h ok
  | .exIntro _ h => exact fun ok => discharge Δ σ h ok
  | .exElim h r => exact fun ok => (discharge Δ σ h ok.1,discharge Δ (extend σ) r ok.2)
  | .refl _ => exact fun _ => ()
  | .replace _ h r => exact fun ok => (discharge Δ σ h ok.1,discharge Δ σ r ok.2)
  | .succNotZero _ => exact fun _ => ()
  | .succInj _ _ => exact fun _ => ()
  | .induction _ _ h r => exact fun ok => (discharge Δ σ h ok.1,discharge Δ (extend σ) r ok.2)

def reuse (ok : slot.Good Δ) (v : Admissible Δ σ w) (G : Ambient Δ w)
    {Γ : List (Formula m)} {A : Formula m} (h : Proof Γ A) (s : safe slot.arity h) :
    Output slot.language σ G Γ A :=
  slot.compile ok v G h (slot.discharge Δ σ h s)

end Slot
end TimeTravelZF.Arithmetic.Certificate.Parameter
