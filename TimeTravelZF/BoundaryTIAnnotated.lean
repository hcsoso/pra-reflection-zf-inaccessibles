import TimeTravelZF.BoundaryTIReflect
set_option autoImplicit false
namespace TimeTravelZF.Inaccessible.Induction.Annotated
open Arithmetic Arithmetic.Program PRLogic PRA.Specialize
open HistoryInduction
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
variable {n m k : Nat} {Δ : List (Formula m)} {P : Formula (n+2)}
  {b : Term n} {σ : Fin n → Term m} {h z : Term m}

/-- P has two leading slots, the private record and the public history.
Only the history participates in the extension comparison. -/
def family (b : Term n) (P : Formula (n+2)) : Family n := ⟨b,.ex P⟩

def put (x : Term m) (σ : Fin n → Term m) : Fin (n+1) → Term m := Fin.cases x σ

def valid (k : Nat) (b : Term n) (P : Formula (n+2)) (σ : Fin n → Term m) (h z : Term m) :=
  Formula.conj (.eq (.binary (Machine.legality k) (.unary .succ (b.subst σ)) h) .one)
    (P.subst (put z (put h σ)))

def admitState (ok : Proof (language k) Δ (valid k b P σ h z)) :
    Proof (language k) Δ ((member (language k) (family b P)).subst (put h σ)) := by
  refine .pair ?_ (.exIntro z ?_)
  · simp only [language,family,Formula.subst,Term.subst_binary,Term.subst_unary,Term.subst_one,
      Term.subst_rename,Term.subst,put,Fin.cases_zero]
    exact ok.left
  · change Proof _ _ ((P.subst (lift (put h σ))).instantiate z)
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

def beginAt {Δ : List (Formula n)} {h z : Term n} (ok : Proof (language k) Δ (valid k b P Term.var h z)) :
    Proof (language k) Δ (nonempty (language k) (family b P)) :=
  .exIntro h (admitState ok)

def extend {u : Term m} (proper : PRA.Proof Δ (.eq (.binary Inaccessible.proper h u) .one))
    (ok : Proof (language k) Δ (valid k b P σ u z)) :
    Proof (language k) Δ ((more (language k) (family b P)).subst (put h σ)) := by
  refine .exIntro u (.pair ?_ ?_)
  · simp only [language,Formula.subst,put,Term.subst_binary,Term.subst_one,Term.subst,Fin.cases_zero]
    change Proof _ _ (.eq (.binary Inaccessible.proper ((rise h).subst (put u Term.var)) u) .one)
    rw [show (rise h).subst (put u Term.var) = h from dropRise h u]
    exact .arithmetic proper
  · let M := member (language k) (family b P)
    change Proof _ _ (((M.rename (Fin.cases 0 (fun i => i.succ.succ))).subst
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

end TimeTravelZF.Inaccessible.Induction.Annotated
