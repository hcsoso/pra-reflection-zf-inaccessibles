import TimeTravelZF.BoundaryTIAnnotated
set_option autoImplicit false
namespace TimeTravelZF.Inaccessible.Induction.Annotated
open Arithmetic Arithmetic.Program PRLogic PRA.Specialize
open HistoryInduction
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
variable {n m k : Nat} {Δ : List (Formula m)} {P : Formula (n+2)}
  {b : Term n} {σ : Fin n → Term m} {h z : Term m}

def params (n : Nat) : Fin n → Term (n+2) := fun i => .var i.succ.succ

def source (k : Nat) (b : Term n) (P : Formula (n+2)) (Δ : List (Formula n)) :=
  P :: (member (language k) (family b P)).weaken :: (Δ.map Formula.weaken).map Formula.weaken

def current (k : Nat) (b : Term n) (P : Formula (n+2)) (Δ : List (Formula n)) :
    Proof (language k) (source k b P Δ) (valid k b P (params n) (.var 1) (.var 0)) := by
  refine .pair (.arithmetic ?_) (.arithmetic ?_)
  · have h : PRA.Proof (source k b P Δ) (member (language k) (family b P)).weaken :=
      .logical (.premise (.succ .zero))
    have d := PRA.Proof.conjLeft h
    simp only [language,family,Formula.rename,Term.rename_binary,
      Term.rename_unary,Term.rename_one,Term.rename] at d
    have eq : b.subst (params n) = (b.rename Fin.succ).rename Fin.succ := by
      rw [← Term.subst_var ((b.rename _).rename _),Term.subst_rename,Term.subst_rename]
      rfl
    rw [eq]
    exact d
  · have ids : put (.var 0) (put (.var 1) (params n)) = Term.var := by
      funext i
      cases i using Fin.cases with
      | zero => rfl
      | succ i => cases i using Fin.cases <;> rfl
    rw [ids,Formula.subst_var]
    exact .logical (.premise .zero)

def goal (k : Nat) (b : Term n) (P : Formula (n+2)) :=
  (more (language k) (family b P)).subst (put (.var 1) (params n))

def advance {Δ : List (Formula n)}
    (step : Proof (language k) (source k b P Δ) (goal k b P)) :
    Proof (language k) Δ (progressive (language k) (family b P)) := by
  let M := member (language k) (family b P)
  have d : Proof (language k) (M :: Δ.map Formula.weaken) M := .arithmetic (.logical (.premise .zero))
  refine .allIntro (.impIntro (.exElim d.right ?_))
  have shift : put (.var 1) (params n) = Term.var ∘ Fin.succ := by
    funext i
    cases i using Fin.cases <;> rfl
  unfold goal at step
  rw [shift,← Formula.subst_rename,Formula.subst_var] at step
  exact step

end TimeTravelZF.Inaccessible.Induction.Annotated
