import TimeTravelZF.CertificateWalkFormula

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Template.Standard
open Program PRLogic PRA Scan Assembly Walk
open Pattern (Slots extend expr)
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
variable {n m k : Nat} {Δ : List (Formula n)} {w t : Term n}
variable {σ : Slots n m} {τ : Slots n k} {r : Action n} {c : Nat}

def language (n : Nat) : Encoding n where
  E := Slots n
  push := extend
  expr σ := expr (σ 0)

def form (σ : Slots n m) (A : Formula m) := (language n).form σ A

structure Stable (Δ : List (Formula n)) (σ : Slots n m) where
  shift : ∀ d j, j ≤ d → ∀ i, Proof Δ (.eq
    (Action.term .shift (.numeral j) (σ d i)) (σ (d+1) i))
  subst : ∀ d j, j ≤ d → ∀ i t, Proof Δ (.eq
    (Action.term (.inst t) (.numeral j) (σ (d+1) i)) (σ d i))

def Stable.push (h : Stable Δ σ) : Stable Δ (extend σ) where
  shift d j le i := by
    cases i using Fin.cases with
    | zero =>
      have e := shiftVar (Δ := Δ) d j
      rw [ite_eq_right (Nat.not_lt_of_ge le)] at e
      exact e
    | succ i => exact h.shift (d+1) j (by omega) i
  subst d j le i t := by
    cases i using Fin.cases with
    | zero =>
      have e := substVar (Δ := Δ) (d+1) j t
      have ht : j < d+1 := by omega
      rw [ite_eq_right (by omega : ¬ d+1 < j),ite_eq_left ht,Nat.add_sub_cancel] at e
      exact e
    | succ i => exact h.subst (d+1) j (by omega) i t

structure Admissible (Δ : List (Formula n)) (σ : Slots n m) (w : Term n) where
  valid : Pattern.Valid Δ w σ
  stable : Stable Δ σ

def scope (Δ : List (Formula n)) : Scope (language n) Δ where
  Valid := Admissible Δ
  extend h := ⟨Pattern.extendOk h.valid,h.stable.push⟩
  term h x := Pattern.exprProof _ (h.valid 0) x

theorem underExpr (τ : Slots n k) (d : Nat) (x : Term k) :
    expr (extend τ d) (x.rename Fin.succ) = expr (τ (d+1)) x := by
  induction x with
  | var i => rfl
  | app f v ih => simp only [Term.rename,expr,ih]

def copyExpr (r : Action n) (d : Term n) (σ τ : Fin m → Term n)
    (h : ∀ i, Proof Δ (.eq (r.term d (σ i)) (τ i))) (x : Term m) :
    Proof Δ (.eq (r.term d (expr σ x)) (expr τ x)) := by
  match x with
  | .var i => exact h i
  | .app f v => exact r.app d _ _ _ _ (fun i => copyExpr r d σ τ h (v i))

def raiseExpr (h : Stable Δ σ) (d : Nat) (x : Term m) :
    Proof Δ (.eq (raised d (expr (σ 0) x)) (expr (σ d) x)) := by
  match d with
  | 0 => exact raisedZero _
  | d+1 =>
    have p := raiseExpr h d x
    have e := (Action.shiftTerm .zero _).symmEq.eqTrans (mapTwo Shift.expr p (.refl .zero))
    exact (raisedNext _ _).eqTrans (e.eqTrans ((Action.shiftTerm _ _).eqTrans
      (copyExpr .shift .zero _ _ (h.shift d 0 (Nat.zero_le d)) x)))

def Fits (Δ : List (Formula n)) (r : Action n) (c : Nat) (σ : Slots n m) (τ : Slots n k)
    (f : Fin m → Term k) :=
  ∀ d i, Proof Δ (.eq (r.term (.numeral (c+d)) (σ d i)) (expr (τ d) (f i)))

variable {f : Fin m → Term k}
def Fits.push (h : Fits Δ r c σ τ f) :
    Fits Δ r (c+1) (extend σ) (extend τ)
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
      (expr (extend τ d) ((f i).rename Fin.succ)))
    rw [underExpr,show c+1+d = c+(d+1) by omega]
    exact h (d+1) i

def Fits.term (h : Fits Δ r c σ τ f) (x : Term m) :
    Proof Δ (.eq (r.term (.numeral c) (expr (σ 0) x)) (expr (τ 0) (x.subst f))) := by
  match x with
  | .var i => exact h 0 i
  | .app g v => exact r.app _ _ _ _ _ (fun i => term h (v i))

end TimeTravelZF.Arithmetic.Certificate.Template.Standard
