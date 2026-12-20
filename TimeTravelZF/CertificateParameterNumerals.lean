import TimeTravelZF.CertificateParameterBinder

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

def weakenFits (h : Stable Δ σ) :
    Fits slot Δ .shift 0 σ (extend σ) (fun i => .var i.succ) := by
  intro d i
  rw [Nat.zero_add]
  exact h.shift d d (Nat.le_refl _) i

def instFits (h : Stable Δ σ) (x : Term m) :
    Fits slot Δ (.inst (slot.expr (σ 0) x)) 0 (extend σ) σ (Fin.cases x Term.var) := by
  intro d i
  rw [Nat.zero_add]
  cases i using Fin.cases with
  | zero =>
    have e := substVar (Δ := Δ) d d (slot.expr (σ 0) x)
    simp only [Nat.lt_irrefl,↓reduceIte] at e
    exact e.eqTrans (slot.raiseExpr h d x)
  | succ i => exact h.subst d d (Nat.le_refl _) i _

def binders (ok : slot.Good Δ) : Binders (slot.scope ok) where
  weaken := by
    intro m e w v A
    rw [Formula.weaken,renForm]
    exact ((slot.weakenFits v.stable).formula A).symmEq
  inst := by
    intro m e w v A x
    exact ((Action.instanceEq _ _).eqTrans ((slot.instFits v.stable x).formula A)).symmEq

def skipEq (h : Stable Δ σ) (A : Formula (m+1)) :
    Proof Δ (.eq (.binary Shift.form (slot.form (extend σ) A) .one)
      (slot.form (extend (extend σ)) (A.rename skip))) := by
  rw [renForm]
  have e : (fun i : Fin (m+1) => Term.var (skip i)) =
      (Fin.cases (.var 0) (fun i : Fin m => (Term.var i.succ).rename Fin.succ) :
        Fin (m+1) → Term (m+2)) := by
    funext i
    cases i using Fin.cases <;> rfl
  rw [e]
  exact (slot.weakenFits h).push.formula A

def advance (h : Stable Δ σ) (A : Formula (m+1)) :
    Proof Δ (.eq (slot.form (extend σ) (atSuccessor A)) (nextFormula (slot.form (extend σ) A))) := by
  let a := slot.form (extend σ) A
  let xs : Fin 1 → Term n := Fin.cases a Fin.elim0
  have p : Proof Δ (.eq (.app (.proj 0) xs) a) := .equation (.proj 0 xs)
  have u := (binaryComp Shift.form _ _ xs p (constantAt 1 xs)).eqTrans (slot.skipEq h A)
  have z := (constantAt Standard.literal xs (Δ := Δ)).eqTrans (Standard.literalEq σ)
  have f := (slot.instFits h.push increment).formula (A.rename skip)
  have uA := composeSkip A
  unfold Formula.instantiate at uA
  rw [uA] at f
  exact ((binaryComp Substitution.instantiate _ _ xs u z).eqTrans
    ((Action.instanceEq _ _).eqTrans f)).symmEq

def numerals (ok : slot.Good Δ) : Numerals (slot.scope ok) where
  zero := fun {_ e _} _ => Standard.zero e
  succ := fun _ _ => .refl _
  advance := fun h A => slot.advance h.stable A

def compile (ok : slot.Good Δ) (v : Admissible Δ σ w) (G : Ambient Δ w) {Γ : List (Formula m)}
    {A : Formula m} (h : Proof Γ A) (eq : Needs slot.language Δ σ h) :
    Output slot.language σ G Γ A :=
  transfer (slot.binders ok) (slot.numerals ok) v G h eq


end Slot
end TimeTravelZF.Arithmetic.Certificate.Parameter
