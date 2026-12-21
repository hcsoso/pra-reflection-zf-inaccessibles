import TimeTravelZF.CertificateRouteDirectSource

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



def cost (k : Nat) :=
  max (Slot.formulaPeak chargeLaw + 1) (max (Slot.formulaPeak keyForm + 1)
    (max (Slot.formulaPeak (screenLaw k) + 1) (Slot.formulaPeak (Transit.law k) + 1)))

structure Arrival (S : Site B) (s : Slot 2) (k : Nat) where
  paid : S.Paid s
  trip : Trip paid k
  result : S.fact (s.form trip.slots (Transit.after k))

def arrive (S : Site B) (k : Nat) (s : Slot 2) (ok : s.Good Uniform.hypotheses)
    (τ : Slots 2 29) (v : Admissible localInputs (replace ρ τ) (W B))
    (eq : B.argument = s.expr (τ 0) (Provenance.address (.var 14)))
    (pay data : Supply B) (xs : List (Supply B))
    (price : previous (s.form τ (charge (Provenance.address (.var 14)))) = Supply.lift pay)
    (frame : previous (s.form τ (screenInputs k)) = Supply.lift data)
    (room : cost k ≤ s.arity) :
    Arrival (Supply.add S (pay :: data :: xs)) (relocate s) k := by
  unfold cost at room
  have a := Nat.le_trans (Nat.le_max_left _ _) room
  have b := Nat.le_trans (Nat.le_max_right _ _) room
  have c := Nat.le_trans (Nat.le_max_right _ _) b
  let r := direct S k s ok τ v eq pay data xs price frame a (Nat.le_trans (Nat.le_max_left _ _) c)
  exact ⟨_,r,r.travel (Nat.le_trans (Nat.le_max_right _ _) c)
    (Nat.le_trans (Nat.le_max_left _ _) b)⟩

end Trip
end Site
end Service
end Route
end TimeTravelZF.Arithmetic.Certificate.AnswerCode