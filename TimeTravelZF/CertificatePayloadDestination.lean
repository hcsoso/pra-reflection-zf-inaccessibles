import TimeTravelZF.CertificatePayloadProjection
set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Parameter.Procedure
open Program PRLogic PRA PRA.Specialize
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open Inaccessible.Induction Inaccessible.Induction.Provenance
open TreeScan TreeScan.Travel Answers
variable {n : Nat} {Δ : List (Formula n)} {slot : Slot 2}
set_option maxHeartbeats 1800000


open Inaccessible.Deduction.Permanent.Merge.Reserve.History (Header)

def payloadValues (s : State n) (labels tape shelf : Term n) :=
  Inaccessible.Induction.Provenance.fields s ++ [labels,tape,shelf]

def payloadTerm (s : State n) (labels tape shelf : Term n) :=
  Answers.pack (payloadValues s labels tape shelf)

def destinations (cfg : Header n) (table input : Term n) (s : State n)
    (labels tape shelf : Term n) :=
  Full.assignAll cfg table s.current.tape input (payloadValues s labels tape shelf)

def unpacked (cfg : Header n) (table input : Term n) (s : State n)
    (labels tape shelf : Term n) :=
  Full.assignAll cfg table s.current.tape input (Answers.vector 20 (payloadTerm s labels tape shelf))

/-- The same witness works for every marked formula over the destination slots.
The final nine slots retain the input, header, table and destination history. -/
def packDestination (gt : 3 < slot.arity) (D : Formula 29) (cfg : Header n)
    (table input : Term n) (s : State n) (labels tape shelf : Term n)
    (h : Procedure slot Δ (D.subst (destinations cfg table input s labels tape shelf))) :
    Procedure slot Δ (D.subst (unpacked cfg table input s labels tape shelf)) := by
  refine transport D gt ?_ h
  intro i
  unfold destinations unpacked Full.assignAll
  split
  · rename_i hi
    exact payloadProjection gt (payloadValues s labels tape shelf) hi hi
  · exact small gt (.refl _)

end TimeTravelZF.Arithmetic.Certificate.Parameter.Procedure