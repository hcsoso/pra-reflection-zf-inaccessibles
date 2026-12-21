import TimeTravelZF.CertificateRouteIssue

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.AnswerCode
open Program Stopping Coding PRLogic PRA Scan Assembly
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open Template (Row HistoryRow pairMove)
open Walk (Action)
variable {n : Nat} {Δ : List (Formula n)} {w g a b t x y p : Term n}
variable {L : HistoryInduction.Language} {f : Program 1}
set_option maxHeartbeats 2000000

namespace Route

open TreeScan.Travel.Inputs (Test.termEq)
open Inaccessible.Deduction.Permanent.Merge.Reserve.History (numberSubst)
open TreeScan.Travel.Inputs.Test (correct)
variable {s e u r : Term n}

namespace Service
open Maximal (existsCode)
open Template (Ambient)
open TreeScan.Travel.Agreement hiding project
open Indexed (X W fetch scan)
open Lifting (ensure open2 open5 ltL ltR)
variable {d k : Term n} {trial : Bool}

open Template.Standard (Fits Admissible)
open Pattern (Slots index)
open Walk (shiftVar substVar raised)
open Parameter (Slot Procedure ArithmeticRow InductionRow)




open Walk (var raisedNext raisedZero)


open Compiler.Layout (localInputs)
open Inaccessible.Induction


open Inaccessible.Induction.Provenance.Frozen

namespace Site
variable {B : Compiler.Layout} {S : Site B} {s : Slot 2}


namespace Trip
variable {k : Nat} (p : S.Paid s) {σ : Slots 2 26}




open Pattern (extend replace)



def Arrival.issue (a : Arrival S s k) (room : Slot.formulaPeak (Transit.issueLaw k) < s.arity) :
    S.fact (s.form a.trip.slots (Transit.funded k)) := by
  have h := S.applyProcedure a.trip.valid a.paid.address.good (Transit.issueProcedure k room)
  unfold Transit.issueLaw at h
  exact applyFact a.paid.address.good a.trip.valid h a.result

structure Issued (S : Site B) (s : Slot 2) (k : Nat) {m : Nat}
    (τ : Slots 2 m) (A : Formula m) extends Delivered S s k τ A where
  funded : S.fact (s.form arrival.trip.slots (Transit.funded k))

def Delivered.issue {m : Nat} {τ : Slots 2 m} {A : Formula m}
    (q : Delivered S s k τ A) (room : Slot.formulaPeak (Transit.issueLaw k) < s.arity) :
    Issued S s k τ A := ⟨q,q.arrival.issue room⟩

end Trip
end Site
end Service
end Route
end TimeTravelZF.Arithmetic.Certificate.AnswerCode