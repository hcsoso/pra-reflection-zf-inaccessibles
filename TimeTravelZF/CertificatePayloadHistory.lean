import TimeTravelZF.CertificatePayloadDestination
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

def nextSlots (t p c tab : Term n) : Fin 4 → Term n :=
  Fin.cases t (Fin.cases p (Fin.cases c (Fin.cases tab Fin.elim0)))

def atHistory (k : Nat) (D : Formula 29) : Formula 4 :=
  .ex (D.subst (Layout.pattern k))

theorem instantiateHistory (k : Nat) (D : Formula 29) (t p c tab z : Term n) :
    ((D.subst (Layout.pattern k)).subst (PRA.Specialize.lift (nextSlots t p c tab))).instantiate z =
      D.subst (Layout.fields k z t p c tab) := by
  unfold Formula.instantiate
  rw [formulaComp,formulaComp]
  apply congrArg (fun f : Fin 29 → Term n => D.subst f)
  funext j
  have e : (fun i => ((PRA.Specialize.lift (nextSlots t p c tab)) i).subst
      (Fin.cases z Term.var)) = (Fin.cases z (nextSlots t p c tab) : Fin 5 → Term n) := by
    funext i
    exact Fin.cases rfl (fun j => dropRise _ _) i
  rw [e,Layout.fieldsSub]
  rfl

def introduceHistory (gt : 3 < slot.arity) (k : Nat) (D : Formula 29)
    (p c tab : Term n) (s : State n) (labels tape shelf : Term n)
    (h : Procedure slot Δ (D.subst (destinations (History.header (Launch.root k c p))
      tab p s labels tape shelf))) :
    Procedure slot Δ ((atHistory k D).subst (nextSlots s.current.tape p c tab)) := by
  rw [atHistory,Formula.subst]
  apply introduce gt (payloadTerm s labels tape shelf)
  change Procedure slot Δ (((D.subst (Layout.pattern k)).subst
    (PRA.Specialize.lift (nextSlots s.current.tape p c tab))).instantiate (payloadTerm s labels tape shelf))
  rw [instantiateHistory]
  exact packDestination gt D _ _ _ _ _ _ _ h

end TimeTravelZF.Arithmetic.Certificate.Parameter.Procedure