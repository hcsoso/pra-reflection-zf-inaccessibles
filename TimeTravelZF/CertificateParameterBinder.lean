import TimeTravelZF.CertificateParameterRec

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

theorem underExpr (τ : Slots n k) (d : Nat) (x : Term k) :
    slot.expr (extend τ d) (x.rename Fin.succ) = slot.expr (τ (d+1)) x := by
  induction x with
  | var i => rfl
  | app f v ih => simp only [Term.rename,expr,ih]

def copyExpr (r : Action n) (d : Term n) (σ τ : Fin m → Term n)
    (h : ∀ i, Proof Δ (.eq (r.term d (σ i)) (τ i))) (x : Term m) :
    Proof Δ (.eq (r.term d (slot.expr σ x)) (slot.expr τ x)) := by
  match x with
  | .var i => exact h i
  | .app f v => exact r.app d _ _ _ _ (fun i => copyExpr r d σ τ h (v i))

def raiseExpr (h : Stable Δ σ) (d : Nat) (x : Term m) :
    Proof Δ (.eq (raised d (slot.expr (σ 0) x)) (slot.expr (σ d) x)) := by
  match d with
  | 0 => exact raisedZero _
  | d+1 =>
    have p := raiseExpr h d x
    have e := (Action.shiftTerm .zero _).symmEq.eqTrans (mapTwo Shift.expr p (.refl .zero))
    exact (raisedNext _ _).eqTrans (e.eqTrans ((Action.shiftTerm _ _).eqTrans
      (slot.copyExpr .shift .zero _ _ (h.shift d 0 (Nat.zero_le d)) x)))

def Fits (Δ : List (Formula n)) (r : Action n) (c : Nat) (σ : Slots n m) (τ : Slots n k)
    (f : Fin m → Term k) :=
  ∀ d i, Proof Δ (.eq (r.term (.numeral (c+d)) (σ d i)) (slot.expr (τ d) (f i)))

variable {slot} {f : Fin m → Term k}
def Fits.push (h : Fits slot Δ r c σ τ f) :
    Fits slot Δ r (c+1) (extend σ) (extend τ)
      (Fin.cases (.var 0) (fun i => (f i).rename Fin.succ)) := by
  intro d i
  cases i using Fin.cases with
  | zero =>
    have lt : d < c+1+d := by omega
    cases r with
    | shift =>
      have e := shiftVar (Δ := Δ) d (c+1+d)
      rw [ite_eq_left lt] at e
      exact e
    | inst t =>
      have e := substVar (Δ := Δ) d (c+1+d) t
      rw [ite_eq_left lt] at e
      exact e
  | succ i =>
    change Proof Δ (.eq (r.term (.numeral (c+1+d)) (σ (d+1) i))
      (slot.expr (extend τ d) ((f i).rename Fin.succ)))
    rw [slot.underExpr,show c+1+d = c+(d+1) by omega]
    exact h (d+1) i

def Fits.term (h : Fits slot Δ r c σ τ f) (x : Term m) :
    Proof Δ (.eq (r.term (.numeral c) (slot.expr (σ 0) x)) (slot.expr (τ 0) (x.subst f))) := by
  match x with
  | .var i => exact h 0 i
  | .app g v => exact r.app _ _ _ _ _ (fun i => term h (v i))

def Fits.formula {m k c : Nat} {σ : Slots n m} {τ : Slots n k} {f : Fin m → Term k}
    (h : Fits slot Δ r c σ τ f) (A : Formula m) :
    Proof Δ (.eq (r.form (.numeral c) (slot.form σ A)) (slot.form τ (A.subst f))) := by
  match A with
  | .falsum => exact r.falsum _
  | .eq x y => exact (r.atom _ _ _).eqTrans (pairMove 1 (h.term x) (h.term y))
  | .conj X Y => exact (r.connective 1 (by decide) (by decide) _ _ _).eqTrans (pairMove 2 (formula h X) (formula h Y))
  | .imp X Y => exact (r.connective 2 (by decide) (by decide) _ _ _).eqTrans (pairMove 3 (formula h X) (formula h Y))
  | .all X => exact (r.binder 3 (by decide) _ _).eqTrans (mapTwo .nodeCode (.refl _) (formula h.push X))
  | .ex X => exact (r.binder 4 (by decide) _ _).eqTrans (mapTwo .nodeCode (.refl _) (formula h.push X))


end Slot
end TimeTravelZF.Arithmetic.Certificate.Parameter
