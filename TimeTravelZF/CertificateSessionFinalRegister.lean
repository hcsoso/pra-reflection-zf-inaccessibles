import TimeTravelZF.CertificateArchiveReentry

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Parameter.Slot
open Program PRLogic PRA Scan Assembly Walk
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open Pattern (Slots extend)
open Template
open Template.Standard (Stable Admissible Populated)
open HistoryInduction (Language Family member more instanceFor)
variable {m : Nat} {Δ : List (Formula 2)} {w g a : Term 2} {σ : Slots 2 m}
variable {L : Language}
variable (slot : Slot 2)

open Inaccessible.Induction.Provenance
open Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command
variable {G : Ambient Δ w}


open Restart.Cutoff.Guarded


open TimeTravelZF.RestartEngine.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Mixed renaming check → prefixTest
open Inaccessible.Induction.Transfer.Funded (Model Packed.input Packed.fuel)
open Inaccessible.Induction.Countdown renaming lifted → upR
open TreeScan.Travel
set_option maxHeartbeats 4000000

open Dynamic
variable (D : Session)

open TreeScan Inaccessible.Deduction.Permanent.Merge.Reserve
open History.Generate



open PRA.Specialize
variable {n : Nat} {Γ : List (Formula n)}

def occurrences (x y : Term n) := registered D x (D.occurrence x y)

def finalRegister (x y u : Term n) :=
  Formula.conj (D.registeredAt x y u)
    (Register.above (occurrences D x y) (.unary .succ (Travel.fst u))).neg

theorem liftOccurrences (x y : Term n) :
    upR (occurrences D x y) = occurrences D (rise x) (rise y) := by
  let f := Term.var ∘ (Fin.succ : Fin n → Fin (n+1))
  have e (A : Formula (n+1)) : upR A = A.subst (lift f) := by
    unfold upR
    rw [← Formula.subst_var (A.rename _),Formula.subst_rename]
    congr 1
    funext i
    cases i using Fin.cases <;> rfl
  have sub (t : Term n) : (rise t).subst (lift f) = rise (rise t) := by
    unfold rise
    rw [Term.subst_rename,← Term.subst_var ((t.rename _).rename _),Term.subst_rename,Term.subst_rename]
    rfl
  rw [e]
  simp only [occurrences,registered,Session.occurrence,Session.substRegister,
    Formula.subst,Inputs.passes,Inputs.bad,Travel.fst,Term.subst_binary,Term.subst_unary,
    Term.subst_zero,Dynamic.packedSub,sub,Term.subst]
  rfl

theorem subOccurrences {l : Nat} (f : Fin n → Term l) (x y : Term n) :
    (occurrences D x y).subst (lift f) =
      occurrences D (x.subst f) (y.subst f) := by
  have e (t : Term n) : (rise t).subst (lift f) = rise (t.subst f) := by
    unfold rise
    rw [Term.subst_rename,← Term.subst_var ((t.subst f).rename _),Term.subst_rename,termComp]
    congr 1
    funext i
    change (f i).rename Fin.succ = _
    rw [← Term.subst_rename,Term.subst_var]
  simp only [occurrences,registered,Session.occurrence,Session.substRegister,
    Formula.subst,Inputs.passes,Inputs.bad,Travel.fst,Term.subst_binary,Term.subst_unary,
    Term.subst_zero,Dynamic.packedSub,e,Term.subst]
  rfl

theorem subFinal {l : Nat} (f : Fin n → Term l) (x y u : Term n) :
    (finalRegister D x y u).subst f =
      finalRegister D (x.subst f) (y.subst f) (u.subst f) := by
  simp only [finalRegister,Formula.neg,Formula.subst,Register.subAbove,subOccurrences,
    Session.substRegister,Travel.fst,Term.subst_unary]

def readFinal (gt : 3 < slot.arity) (x y : Term n) {Ξ : List (Formula (n+1))}
    (h : Procedure slot Ξ (Register.last (occurrences D x y))) :
    Procedure slot Ξ (finalRegister D (rise x) (rise y) (.var 0)) := by
  unfold Register.last at h
  rw [liftOccurrences] at h
  exact join gt h.conjLeft.conjRight h.conjRight

def passedRegister (x y u : Term n) (h : Procedure slot Γ (D.registeredAt x y u)) :
    Procedure slot Γ (Inputs.passes (prefixTest D.k D.policy) (Travel.fst u)
      (Dynamic.packed D.fuel D.k x)) :=
  h.conjLeft.conjLeft.conjLeft.conjLeft.conjLeft.conjLeft

def offerNext (gt : 3 < slot.arity) (x y u b : Term n)
    (h : Procedure slot Γ (D.registeredAt x y u))
    (ge : Procedure slot Γ (Internal.lower (Travel.fst u) b)) :
    Procedure slot Γ (Register.above (occurrences D x y) b) := by
  refine .introduce gt u ?_
  simp only [Formula.instantiate, Register.witness,occurrences,registered,Formula.subst,
    Inputs.passes,Inputs.bad,Internal.lower,Travel.fst,Term.subst_unary,Term.subst_binary,
    Term.subst_zero,Dynamic.packedSub,dropRise,Term.subst,Fin.cases_zero,
    Session.occurrence,Session.substRegister]
  exact join gt (join gt (slot.passedRegister D x y u h) h) ge

def excludeNext (gt : 3 < slot.arity) (x y u z : Term n)
    (last : Procedure slot Γ (finalRegister D x y u))
    (step : Procedure slot Γ (D.registeredAt x y z))
    (later : Procedure slot Γ (Internal.lower (Travel.fst z) (.unary .succ (Travel.fst u)))) :
    Procedure slot Γ .falsum :=
  last.conjRight.impElim (slot.offerNext D gt x y z _ step later)

end TimeTravelZF.Arithmetic.Certificate.Parameter.Slot
