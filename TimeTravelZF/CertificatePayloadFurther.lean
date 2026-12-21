import TimeTravelZF.CertificatePayloadExtension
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

def joinTwo {A B : Formula n} (gt : 3 < slot.arity)
    (l : Procedure slot Δ A) (r : Procedure slot Δ B) :
    Procedure slot Δ (.conj A B) :=
  .impElim (.impElim (.small gt (.impIntro (.impIntro
    (.conjIntro (.logical (.premise (.succ .zero))) (.logical (.premise .zero)))))) l) r

def introduceFurther (gt : 3 < slot.arity) (k : Nat) (D : Formula 29)
    (old p c tab : Term n) (s : State n) (labels tape shelf : Term n)
    (edge : Procedure slot Δ (.eq (.binary (language k).proper old s.current.tape) .one))
    (legal : Procedure slot Δ (.eq (.binary (language k).legal (budget k p c) s.current.tape) .one))
    (h : Procedure slot Δ (D.subst (destinations (History.header (Launch.root k c p))
      tab p s labels tape shelf))) :
    Procedure slot Δ ((further k D).subst (nextSlots old p c tab)) := by
  rw [further,Formula.subst]
  apply introduce gt s.current.tape
  change Procedure slot Δ (((furtherBody k D (.var 1) (.var 2) (.var 3) (.var 4) (.var 0)).subst
    (PRA.Specialize.lift (nextSlots old p c tab))).instantiate s.current.tape)
  rw [instantiateFurther]
  exact joinTwo gt edge (joinTwo gt legal (introduceHistory gt k D p c tab s labels tape shelf h))

end TimeTravelZF.Arithmetic.Certificate.Parameter.Procedure