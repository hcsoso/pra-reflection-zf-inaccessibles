import TimeTravelZF.CertificateTI

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Base
open PRLogic Program Stopping Coding Scan Scan.MP
variable {n : Nat} {Γ : List (Formula n)} {A : Formula n}

/-- The embedded logical calculus has the same encodings as the
corresponding PRA rules. Premises are the only residual logical leaves. -/
def fromLogic : {n : Nat} → {Γ : List (Formula n)} → {A : Formula n} →
    Derivation Γ A → PRA.Proof Γ A
  | _, _, _, .premise i => .logical (.premise i)
  | _, _, _, .impIntro h => .impIntro (fromLogic h)
  | _, _, _, .impElim h a => .impElim (fromLogic h) (fromLogic a)
  | _, _, _, .conjLeft h => .conjLeft (fromLogic h)
  | _, _, _, .conjRight h => .conjRight (fromLogic h)
  | _, _, _, .allIntro h => .allIntro (fromLogic h)
  | _, _, _, .allElim t h => .allElim t (fromLogic h)
  | _, _, _, .exElim h a => .exElim (fromLogic h) (fromLogic a)

theorem logicCode (h : Derivation Γ A) : arithmetic (fromLogic h) = logic h := by
  induction h <;> simp only [fromLogic,arithmetic,logic, *]

def Derives (p : Nat) (Γ : List (Formula n)) (A : Formula n) :=
  ∃ h : PRA.Proof Γ A, p = arithmetic h

def Record (p s : Nat) :=
  ∃ (n : Nat) (Γ : List (Formula n)) (A : Formula n), s = sequent Γ A ∧ Derives p Γ A

theorem recover {p : Nat} (h : Record p (sequent Γ A)) : Derives p Γ A := by
  obtain ⟨m,Δ,B,eq,d⟩ := h
  obtain ⟨rfl,e⟩ := splitNode eq
  obtain ⟨g,u⟩ := splitNode e
  rw [contextUnique _ _ g,formulaUnique _ _ u]
  exact d

def Good (p s : Nat) := s = 0 ∨ Record p s
def sound (step : Program 2) := ∀ p, Good p ((course step).eval (Fin.cases p Fin.elim0))
def complete (step : Program 2) := ∀ {m : Nat} {Δ : List (Formula m)} {B : Formula m}
  (d : PRA.Proof Δ B), (course step).eval (Fin.cases (arithmetic d) Fin.elim0) = sequent Δ B

open Aux.Replay.Numeric.Internal (gate)

/-- The wrapper compares the explicit sequent of an arithmetic leaf
with the recursively computed result. The zero code is never a proof. -/
def checker (step : Program 2) : Program 1 :=
  let row := lhs (.proj 0 : Program 1)
  let p := rhs (.proj 0 : Program 1)
  ifZero.apply₃ (.proj 0) (.zero 1) (gate row ((course step).apply₁ p) row)

theorem checkerValue (step : Program 2) (z : Nat) :
    (checker step).eval (Fin.cases z Fin.elim0) =
      if z = 0 then 0 else
        if fstN z = (course step).eval (Fin.cases (sndN z) Fin.elim0) then fstN z else 0 := by
  rw [checker,app₃,eval_ifZero,gateValue,lhsValue,app₁,rhsValue,project]
  rfl

theorem leafSound (L : HistoryInduction.Language) {step : Program 2} (s : sound step)
    (z : Nat) : let u := (checker step).eval (Fin.cases z Fin.elim0)
    u = 0 ∨ Represents L (node 0 z) u := by
  dsimp only
  rw [checkerValue]
  split
  · exact .inl rfl
  next live =>
    split
    next eq =>
      have h := s (sndN z)
      rw [← eq] at h
      rcases h with e | ⟨m,Δ,B,r,d,hd⟩
      · exact .inl e
      have enc : z = node (sequent Δ B) (arithmetic d) :=
        (fields _ live).trans (by rw [r,hd])
      exact .inr ⟨m,Δ,B,.arithmetic d,congrArg (node 0) enc,r⟩
    next => exact .inl rfl

theorem leafComplete {step : Program 2} (c : complete step) (h : PRA.Proof Γ A) :
    (checker step).eval (Fin.cases (node (sequent Γ A) (arithmetic h)) Fin.elim0) = sequent Γ A := by
  rw [checkerValue,fstNode,sndNode,c h]
  simp only [show node (sequent Γ A) (arithmetic h) ≠ 0 from node_ne_nil _ _,↓reduceIte]

theorem exact (L : HistoryInduction.Language) {step : Program 2}
    (s : sound step) (c : complete step) : Rules.Exact L (TI.rules L (checker step)) :=
  TI.exactOfBase L _ (leafSound L s) (leafComplete c)

end TimeTravelZF.Arithmetic.Certificate.Base