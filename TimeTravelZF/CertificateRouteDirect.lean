import TimeTravelZF.CertificateRouteTwice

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


def direct (S : Site B) (k : Nat) (s : Slot 2) (ok : s.Good Uniform.hypotheses)
    (τ : Slots 2 29) (v : Admissible localInputs (replace ρ τ) (W B))
    (eq : B.argument = s.expr (τ 0) (Provenance.address (.var 14)))
    (pay data : Supply B) (xs : List (Supply B))
    (cost : previous (s.form τ (charge (Provenance.address (.var 14)))) = Supply.lift pay)
    (frame : previous (s.form τ (screenInputs k)) = Supply.lift data)
    (fuel : Slot.formulaPeak chargeLaw < s.arity)
    (cap : Slot.formulaPeak (screenLaw k) < s.arity) :
    Trip (S.withPayment s ok τ v _ eq pay (data :: xs) cost fuel) k := by
  let p := S.withPayment s ok τ v _ eq pay (data :: xs) cost fuel
  have h := Supply.access S [pay] xs data
  rw [← frame] at h
  have pre := h.cast (across s ok τ v (screenInputs k))
  exact screen p (twiceOk v) pre (fun _ => rfl) cap

end Trip
end Site
end Service
end Route
end TimeTravelZF.Arithmetic.Certificate.AnswerCode