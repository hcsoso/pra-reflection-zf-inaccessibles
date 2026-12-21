import TimeTravelZF.CertificateRouteCopySupply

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



structure Forwarded (S : Site B) (s : Slot 2) (k : Nat) {m : Nat}
    (τ : Slots 2 m) (A F : Formula m) extends Issued S s k τ A where
  copied : S.fact (s.form τ F)

def attach {m : Nat} {A : Formula m} (S : Site B) (s : Slot 2) (ok : s.Good Uniform.hypotheses)
    (τ : Slots 2 m) (v : Admissible localInputs (replace ρ τ) (W B))
    (F : Formula m) (ys : List (Supply B)) (a : Supply B) (xs : List (Supply B))
    (shape : a.formula = s.form τ F)
    (q : Delivered (Supply.add S (ys ++ a :: xs)) (relocate s) k (twice (replace ρ τ)) A)
    (room : Slot.formulaPeak (Transit.issueLaw k) < s.arity) :
    Forwarded (Supply.add S (ys ++ a :: xs)) (relocate s) k (twice (replace ρ τ)) A F :=
  ⟨q.issue room,(deliver S s ok τ v F ys a xs shape q.arrival).records⟩

end Trip
end Site
end Service
end Route
end TimeTravelZF.Arithmetic.Certificate.AnswerCode