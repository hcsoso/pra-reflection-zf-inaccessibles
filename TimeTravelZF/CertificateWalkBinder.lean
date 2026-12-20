import TimeTravelZF.CertificateWalkSlots

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Template.Standard
open Program PRLogic PRA Scan Assembly Walk
open Pattern (Slots extend expr)
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
variable {n m k : Nat} {Δ : List (Formula n)} {w t : Term n}
variable {σ : Slots n m} {τ : Slots n k} {r : Action n} {c : Nat}

def Fits.formula {m k c : Nat} {σ : Slots n m} {τ : Slots n k} {f : Fin m → Term k}
    (h : Fits Δ r c σ τ f) (A : Formula m) :
    Proof Δ (.eq (r.form (.numeral c) (form σ A)) (form τ (A.subst f))) := by
  match A with
  | .falsum => exact r.falsum _
  | .eq x y => exact (r.atom _ _ _).eqTrans (pairMove 1 (h.term x) (h.term y))
  | .conj X Y => exact (r.connective 1 (by decide) (by decide) _ _ _).eqTrans (pairMove 2 (formula h X) (formula h Y))
  | .imp X Y => exact (r.connective 2 (by decide) (by decide) _ _ _).eqTrans (pairMove 3 (formula h X) (formula h Y))
  | .all X => exact (r.binder 3 (by decide) _ _).eqTrans (mapTwo .nodeCode (.refl _) (formula h.push X))
  | .ex X => exact (r.binder 4 (by decide) _ _).eqTrans (mapTwo .nodeCode (.refl _) (formula h.push X))

theorem renTerm (f : Fin m → Fin k) (t : Term m) :
    t.rename f = t.subst (fun i => .var (f i)) := by
  induction t with
  | var i => rfl
  | app g v ih => simp only [Term.rename,Term.subst,ih]

theorem renForm (f : Fin m → Fin k) (A : Formula m) :
    A.rename f = A.subst (fun i => .var (f i)) := by
  induction A generalizing k with
  | falsum => rfl
  | eq x y => simp only [Formula.rename,Formula.subst,renTerm]
  | conj X Y l r | imp X Y l r => simp only [Formula.rename,Formula.subst,l,r]
  | @all m X ih | @ex m X ih =>
    have p : (fun i : Fin (m+1) => Term.var (Fin.cases (0 : Fin (k+1))
        (fun j => (f j).succ) i)) =
        (Fin.cases (.var 0) (fun j => (Term.var (f j)).rename Fin.succ) :
          Fin (m+1) → Term (k+1)) := by
      funext i
      cases i using Fin.cases <;> rfl
    simp only [Formula.rename,Formula.subst,ih,p]

def weakenFits (h : Stable Δ σ) :
    Fits Δ .shift 0 σ (extend σ) (fun i => .var i.succ) := by
  intro d i
  rw [Nat.zero_add]
  exact h.shift d d (Nat.le_refl _) i

def instFits (h : Stable Δ σ) (x : Term m) :
    Fits Δ (.inst (expr (σ 0) x)) 0 (extend σ) σ (Fin.cases x Term.var) := by
  intro d i
  rw [Nat.zero_add]
  cases i using Fin.cases with
  | zero =>
    have e := substVar (Δ := Δ) d d (expr (σ 0) x)
    simp only [Nat.lt_irrefl,↓reduceIte] at e
    exact e.eqTrans (raiseExpr h d x)
  | succ i => exact h.subst d d (Nat.le_refl _) i _

def binders (Δ : List (Formula n)) : Binders (scope Δ) where
  weaken := by
    intro m e w v A
    rw [Formula.weaken,renForm]
    exact ((weakenFits v.stable).formula A).symmEq
  inst := by
    intro m e w v A x
    exact ((Action.instanceEq _ _).eqTrans ((instFits v.stable x).formula A)).symmEq

end TimeTravelZF.Arithmetic.Certificate.Template.Standard
