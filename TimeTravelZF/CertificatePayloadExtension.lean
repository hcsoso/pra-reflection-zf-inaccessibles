import TimeTravelZF.CertificatePayloadHistory
set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Parameter.Procedure
open Program PRLogic PRA PRA.Specialize
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open Inaccessible.Induction Inaccessible.Induction.Provenance
open TreeScan TreeScan.Travel Answers
variable {n : Nat} {Δ : List (Formula n)} {slot : Slot 2}
set_option maxHeartbeats 1800000


open Inaccessible.Deduction.Permanent.Merge.Reserve
open History.Generate.Command

def budget (k : Nat) (p c : Term n) := (History.header (Launch.root k c p)).budget

theorem subBudget {m : Nat} (σ : Fin n → Term m) (k : Nat) (p c : Term n) :
    (budget k p c).subst σ = budget k (p.subst σ) (c.subst σ) := by
  have h := Layout.headerSub σ (Launch.root k c p)
  rw [Restart.Cutoff.rootSub] at h
  exact congrArg History.Header.budget h

def furtherBody (k : Nat) (D : Formula 29) (old p c tab t : Term n) : Formula n :=
  .conj (.eq (.binary (language k).proper old t) .one)
    (.conj (.eq (.binary (language k).legal (budget k p c) t) .one)
      ((atHistory k D).subst (nextSlots t p c tab)))

def further (k : Nat) (D : Formula 29) : Formula 4 :=
  .ex (furtherBody k D (.var 1) (.var 2) (.var 3) (.var 4) (.var 0))

theorem subFurther {m : Nat} (σ : Fin n → Term m) (k : Nat) (D : Formula 29)
    (old p c tab t : Term n) :
    (furtherBody k D old p c tab t).subst σ =
      furtherBody k D (old.subst σ) (p.subst σ) (c.subst σ) (tab.subst σ) (t.subst σ) := by
  unfold furtherBody
  rw [Formula.subst,Formula.subst,Formula.subst,Formula.subst,formulaComp]
  have e : (fun j => (nextSlots t p c tab j).subst σ) =
      nextSlots (t.subst σ) (p.subst σ) (c.subst σ) (tab.subst σ) := by
    funext i
    exact Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun i => Fin.elim0 i)))) i
  rw [e,Term.subst_binary,Term.subst_binary,subBudget,Term.subst_one]

theorem instantiateFurther (k : Nat) (D : Formula 29) (old p c tab t : Term n) :
    ((furtherBody k D (.var 1) (.var 2) (.var 3) (.var 4) (.var 0)).subst
      (PRA.Specialize.lift (nextSlots old p c tab))).instantiate t =
      furtherBody k D old p c tab t := by
  rw [Formula.instantiate,formulaComp,subFurther]
  change furtherBody k D ((rise old).subst (Fin.cases t Term.var))
    ((rise p).subst (Fin.cases t Term.var)) ((rise c).subst (Fin.cases t Term.var))
    ((rise tab).subst (Fin.cases t Term.var)) t = _
  rw [dropRise,dropRise,dropRise,dropRise]

end TimeTravelZF.Arithmetic.Certificate.Parameter.Procedure