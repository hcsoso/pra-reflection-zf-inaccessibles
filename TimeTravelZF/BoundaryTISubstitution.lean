import TimeTravelZF.BoundaryTIContext
set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.HistoryInduction
open PRLogic PRA.Specialize
variable {n m : Nat} {L : Language} {Δ Γ : List (Formula n)} {A B : Formula n}


def Family.subst (F : Family n) (σ : Fin n → Term m) : Family m :=
  ⟨F.budgetPred.subst σ, F.property.subst (lift σ)⟩

theorem memberSubst (L : Language) (F : Family n) (σ : Fin n → Term m) :
    (member L F).subst (lift σ) = member L (F.subst σ) := by
  simp only [member,Family.subst,Formula.subst,Term.subst_binary,Term.subst_unary,Term.subst_one,
    Term.subst_rename,Term.subst]
  rw [renameAfter]
  rfl

theorem skipSubst (A : Formula (n+1)) (σ : Fin n → Term m) :
    (A.rename (Fin.cases 0 (fun i => i.succ.succ))).subst (lift (lift σ)) =
      (A.subst (lift σ)).rename (Fin.cases 0 (fun i => i.succ.succ)) := by
  rw [Formula.subst_rename,← Formula.subst_var ((A.subst _).rename _),Formula.subst_rename,formulaComp]
  congr 1
  funext i
  cases i using Fin.cases with
  | zero => rfl
  | succ i =>
    let t := σ i
    change (t.rename Fin.succ).rename Fin.succ =
      (t.rename Fin.succ).subst (Term.var ∘ (Fin.cases 0 (fun i => i.succ.succ)))
    rw [← Term.subst_var ((t.rename Fin.succ).rename Fin.succ),Term.subst_rename,
      Term.subst_rename,Term.subst_rename]
    rfl

theorem moreSubst (L : Language) (F : Family n) (σ : Fin n → Term m) :
    (more L F).subst (lift σ) = more L (F.subst σ) := by
  unfold more
  apply congrArg Formula.ex
  change (Formula.conj _ _).subst (lift (lift σ)) = _
  rw [Formula.subst,skipSubst,memberSubst,Formula.subst,Term.subst_binary,Term.subst_one]
  rfl

theorem instanceSubst (L : Language) (F : Family n) (σ : Fin n → Term m) :
    (instanceFor L F).subst σ = instanceFor L (F.subst σ) := by
  unfold instanceFor nonempty maximal
  rw [Formula.subst]
  have e := memberSubst L F σ
  have h := moreSubst L F σ
  change Formula.imp (.ex ((member L F).subst (lift σ)))
    (.ex (.conj ((member L F).subst (lift σ)) ((more L F).subst (lift σ)).neg)) = _
  rw [e,h]

def Proof.specialize {n m : Nat} {Δ : List (Formula n)} {A : Formula n} (σ : Fin n → Term m) (d : Proof L Δ A) :
    Proof L (ctx σ Δ) (A.subst σ) :=
  match d with
  | .arithmetic h => .arithmetic (PRA.Specialize.proof σ h)
  | .ti F => by rw [instanceSubst]; exact .ti _
  | .impIntro h => .impIntro (Proof.specialize σ h)
  | .mp u v => .mp (Proof.specialize σ u) (Proof.specialize σ v)
  | .allIntro h => by
    have q := Proof.specialize (lift σ) h
    rw [ctxLift] at q
    exact .allIntro q

end TimeTravelZF.Arithmetic.HistoryInduction
