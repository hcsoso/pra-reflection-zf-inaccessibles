import TimeTravelZF.CertificateWalkBinder

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Template.Standard
open Program PRLogic PRA Scan Assembly Walk
open Pattern (Slots extend expr)
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
variable {n m k : Nat} {Δ : List (Formula n)} {w t : Term n}
variable {σ : Slots n m} {τ : Slots n k} {r : Action n} {c : Nat}

open Coding (node)
def zero (σ : Slots n m) : Proof Δ (.eq (expr (σ 0) .zero) zeroCode) := by
  let f := program (.zero 0)
  have u := nodeNumeral (Δ := Δ) f 0
  have v := (nodeNumeral (Δ := Δ) 0 (node f 0)).eqTrans (mapTwo .nodeCode (.refl _) u)
  exact ((nodeNumeral (Δ := Δ) 1 (node 0 (node f 0))).eqTrans (mapTwo .nodeCode (.refl _) v)).symmEq

def increment : Term (m+1) := .unary .succ (.var 0)
def literal := Certificate.term (increment (m := 0))

def literalEq (σ : Slots n m) :
    Proof Δ (.eq (.numeral literal) (expr (extend σ 0) increment)) := by
  let f := program .succ
  let x := node 0 0
  have h := nodeNumeral (Δ := Δ) 0 0
  have u := (nodeNumeral (Δ := Δ) x 0).eqTrans (mapTwo .nodeCode h (.refl _))
  have v := (nodeNumeral (Δ := Δ) f (node x 0)).eqTrans (mapTwo .nodeCode (.refl _) u)
  have r := (nodeNumeral (Δ := Δ) 1 (node f (node x 0))).eqTrans (mapTwo .nodeCode (.refl _) v)
  exact (nodeNumeral (Δ := Δ) 1 (node 1 (node f (node x 0)))).eqTrans (mapTwo .nodeCode (.refl _) r)

def skip : Fin (m+1) → Fin (m+2) := Fin.cases 0 (fun i => i.succ.succ)

def skipEq (h : Stable Δ σ) (A : Formula (m+1)) :
    Proof Δ (.eq (.binary Shift.form (form (extend σ) A) .one)
      (form (extend (extend σ)) (A.rename skip))) := by
  rw [renForm]
  have e : (fun i : Fin (m+1) => Term.var (skip i)) =
      (Fin.cases (.var 0) (fun i : Fin m => (Term.var i.succ).rename Fin.succ) :
        Fin (m+1) → Term (m+2)) := by
    funext i
    cases i using Fin.cases <;> rfl
  rw [e]
  exact (weakenFits h).push.formula A

theorem composeSkip (A : Formula (m+1)) : (A.rename skip).instantiate increment = atSuccessor A := by
  rw [Formula.instantiate,Formula.subst_rename]
  have sub : (Fin.cases increment Term.var) ∘ (skip (m := m)) =
      (Fin.cases increment (fun i : Fin m => Term.var i.succ) : Fin (m+1) → Term (m+1)) := by
    funext i
    cases i using Fin.cases <;> rfl
  rw [sub]
  rfl

def advance (h : Stable Δ σ) (A : Formula (m+1)) :
    Proof Δ (.eq (form (extend σ) (atSuccessor A)) (nextFormula (form (extend σ) A))) := by
  let a := form (extend σ) A
  let xs : Fin 1 → Term n := Fin.cases a Fin.elim0
  have p : Proof Δ (.eq (.app (.proj 0) xs) a) := .equation (.proj 0 xs)
  have u := (binaryComp Shift.form _ _ xs p (constantAt 1 xs)).eqTrans (skipEq h A)
  have z := (constantAt literal xs (Δ := Δ)).eqTrans (literalEq σ)
  have f := (instFits h.push increment).formula (A.rename skip)
  have uA := composeSkip A
  unfold Formula.instantiate at uA
  rw [uA] at f
  exact ((binaryComp Substitution.instantiate _ _ xs u z).eqTrans
    ((Action.instanceEq _ _).eqTrans f)).symmEq

def numerals (Δ : List (Formula n)) : Numerals (scope Δ) where
  zero := fun {_ e _} _ => zero e
  succ := fun _ _ => .refl _
  advance := fun h A => advance h.stable A

def compile (v : Admissible Δ σ w) (G : Ambient Δ w) {Γ : List (Formula m)}
    {A : Formula m} (h : Proof Γ A) (eq : Needs (language n) Δ σ h) :
    Output (language n) σ G Γ A :=
  transfer (binders Δ) (numerals Δ) v G h eq

end TimeTravelZF.Arithmetic.Certificate.Template.Standard
