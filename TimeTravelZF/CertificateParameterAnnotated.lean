import TimeTravelZF.CertificateParameterLogic

set_option autoImplicit false
namespace TimeTravelZF.Inaccessible.Induction.Annotated.Guarded
open Arithmetic Arithmetic.Program PRLogic PRA.Specialize
open HistoryInduction
open Arithmetic.Certificate.Parameter
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
variable {n m k : Nat} {Δ : List (Formula m)} {P : Formula (n+2)}
  {b : Term n} {σ : Fin n → Term m} {h z : Term m}

def admitState (ok : InductionRow (language k) Δ (valid k b P σ h z)) :
    InductionRow (language k) Δ ((member (language k) (family b P)).subst (put h σ)) := by
  refine .pair ?_ (.exIntro z ?_)
  · simp only [language,family,Formula.subst,Term.subst_binary,Term.subst_unary,Term.subst_one,
      Term.subst_rename,Term.subst,put,Fin.cases_zero]
    exact ok.left
  · change InductionRow _ _ ((P.subst (lift (put h σ))).instantiate z)
    rw [Formula.instantiate,formulaComp]
    have e : (fun i => (lift (put h σ) i).subst (put z Term.var)) = put z (put h σ) := by
      funext i
      cases i using Fin.cases with
      | zero => rfl
      | succ i =>
        change ((put h σ i).rename Fin.succ).subst (put z Term.var) = put h σ i
        rw [Term.subst_rename]
        exact Term.subst_var _
    exact e.symm ▸ ok.right

def beginAt {Δ : List (Formula n)} {h z : Term n} (ok : InductionRow (language k) Δ (valid k b P Term.var h z)) :
    InductionRow (language k) Δ (nonempty (language k) (family b P)) :=
  .exIntro h (admitState ok)

def extend {u : Term m} (proper : ArithmeticRow Δ (.eq (.binary Inaccessible.proper h u) .one))
    (ok : InductionRow (language k) Δ (valid k b P σ u z)) :
    InductionRow (language k) Δ ((more (language k) (family b P)).subst (put h σ)) := by
  refine .exIntro u (.pair ?_ ?_)
  · simp only [language,Formula.subst,put,Term.subst_binary,Term.subst_one,Term.subst,Fin.cases_zero]
    change InductionRow _ _ (.eq (.binary Inaccessible.proper ((rise h).subst (put u Term.var)) u) .one)
    rw [show (rise h).subst (put u Term.var) = h from dropRise h u]
    exact .arithmetic proper
  · let M := member (language k) (family b P)
    change InductionRow _ _ (((M.rename (Fin.cases 0 (fun i => i.succ.succ))).subst
      (lift (put h σ))).instantiate u)
    rw [Formula.instantiate,formulaComp,Formula.subst_rename]
    have e : (fun i => (lift (put h σ) i).subst (put u Term.var)) ∘
        (Fin.cases 0 (fun i : Fin n => i.succ.succ)) = put u σ := by
      funext i
      cases i using Fin.cases with
      | zero => rfl
      | succ i =>
        change ((σ i).rename Fin.succ).subst (put u Term.var) = σ i
        rw [Term.subst_rename]
        exact Term.subst_var _
    exact e.symm ▸ admitState ok

def advance {Δ : List (Formula n)}
    (step : InductionRow (language k) (source k b P Δ) (goal k b P)) :
    InductionRow (language k) Δ (progressive (language k) (family b P)) := by
  let M := member (language k) (family b P)
  have d : InductionRow (language k) (M :: Δ.map Formula.weaken) M := .arithmetic (.logical (.premise .zero))
  refine .allIntro (.impIntro (.exElim d.right ?_))
  have shift : put (.var 1) (params n) = Term.var ∘ Fin.succ := by
    funext i
    cases i using Fin.cases <;> rfl
  unfold goal at step
  rw [shift,← Formula.subst_rename,Formula.subst_var] at step
  exact step


end TimeTravelZF.Inaccessible.Induction.Annotated.Guarded
