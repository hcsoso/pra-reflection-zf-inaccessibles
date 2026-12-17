import TimeTravelZF.Maximality
import TimeTravelZF.Weakening
set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.PRA.Specialize
open PRLogic
variable {m n k : Nat} {Δ : List (Formula m)} {A : Formula m}


def lift (σ : Fin m → Term n) : Fin (m+1) → Term (n+1) :=
  Fin.cases (.var 0) (fun i => (σ i).rename Fin.succ)

theorem termComp (t : Term m) (σ : Fin m → Term n) (τ : Fin n → Term k) :
    (t.subst σ).subst τ = t.subst (fun i => (σ i).subst τ) := by
  induction t with
  | var => rfl
  | app f args ih => simp only [Term.subst,ih]

theorem renameAfter (t : Term m) (σ : Fin m → Term n) (τ : Fin n → Fin k) :
    (t.subst σ).rename τ = t.subst (fun i => (σ i).rename τ) := by
  induction t with
  | var => rfl
  | app f args ih => simp only [Term.rename,Term.subst,ih]

theorem liftComp (σ : Fin m → Term n) (τ : Fin n → Term k) :
    (fun i => (lift σ i).subst (lift τ)) = lift (fun i => (σ i).subst τ) := by
  funext i
  cases i using Fin.cases with
  | zero => rfl
  | succ i =>
    change ((σ i).rename Fin.succ).subst (lift τ) = ((σ i).subst τ).rename Fin.succ
    rw [Term.subst_rename,renameAfter]
    rfl

theorem formulaComp (A : Formula m) (σ : Fin m → Term n) (τ : Fin n → Term k) :
    (A.subst σ).subst τ = A.subst (fun i => (σ i).subst τ) := by
  induction A generalizing n k with
  | falsum => rfl
  | eq => simp only [Formula.subst,termComp]
  | conj _ _ l r | imp _ _ l r => simp only [Formula.subst,l,r]
  | all A ih | ex A ih =>
    have h := (ih (lift σ) (lift τ)).trans (congrArg (fun f => A.subst f) (liftComp σ τ))
    first | exact congrArg Formula.all h | exact congrArg Formula.ex h

theorem instantiate (A : Formula (m+1)) (t : Term m) (σ : Fin m → Term n) :
    (A.instantiate t).subst σ = (A.subst (lift σ)).instantiate (t.subst σ) := by
  unfold Formula.instantiate
  rw [formulaComp,formulaComp]
  congr 1
  funext i
  cases i using Fin.cases with
  | zero => rfl
  | succ i =>
    change σ i = ((σ i).rename Fin.succ).subst (Fin.cases (t.subst σ) Term.var)
    rw [Term.subst_rename]
    exact (Term.subst_var _).symm

theorem shift (A : Formula m) (σ : Fin m → Term n) :
    A.weaken.subst (lift σ) = (A.subst σ).weaken := by
  have ren {a b : Nat} (B : Formula a) (f : Fin a → Fin b) :
      B.rename f = B.subst (Term.var ∘ f) := by
    rw [← Formula.subst_var (B.rename f),Formula.subst_rename]
  rw [Formula.weaken,Formula.subst_rename,Formula.weaken,ren,formulaComp]
  congr 1
  funext j
  change (σ j).rename Fin.succ = (σ j).subst (Term.var ∘ Fin.succ)
  rw [← Term.subst_var ((σ j).rename Fin.succ),Term.subst_rename]

def ctx (σ : Fin m → Term n) (Δ : List (Formula m)) := Δ.map (Formula.subst σ)

theorem ctxLift (σ : Fin m → Term n) (Δ : List (Formula m)) :
    ctx (lift σ) (Δ.map Formula.weaken) = (ctx σ Δ).map Formula.weaken := by
  simp only [ctx,List.map_map,Function.comp_def,shift]

theorem successor (A : Formula (m+1)) (σ : Fin m → Term n) :
    (atSuccessor A).subst (lift σ) = atSuccessor (A.subst (lift σ)) := by
  unfold atSuccessor
  rw [formulaComp,formulaComp]
  congr 1
  funext j
  cases j using Fin.cases with
  | zero => simp only [Term.subst_unary,Term.subst,lift,Fin.cases_zero]
  | succ j =>
    change (σ j).rename Fin.succ = ((σ j).rename Fin.succ).subst
      (Fin.cases (.unary .succ (.var 0)) (fun i => .var i.succ))
    rw [Term.subst_rename,← Term.subst_var ((σ j).rename Fin.succ),Term.subst_rename]
    rfl

theorem free (σ : Fin m → Term n) (h : QuantifierFree A) : QuantifierFree (A.subst σ) := by
  induction h with
  | falsum => exact .falsum
  | eq => exact .eq _ _
  | imp _ _ l r => exact .imp l r
  | conj _ _ l r => exact .conj l r

end TimeTravelZF.Arithmetic.PRA.Specialize
