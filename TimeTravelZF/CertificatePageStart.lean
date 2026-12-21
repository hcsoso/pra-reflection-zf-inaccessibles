import TimeTravelZF.CertificatePageDescent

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




open Provenance (afterPair afterSite advanced)
open Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Frame (fuel)
open Admission.Verify.Issue (covers available)
open SourceProgram (value)
variable {m : Nat} {τ : Slots 2 m} {A : Formula m}

namespace Issued

open ClaimCode.Path.ArithmeticRead.Logic.Machine.Denied
open ClaimCode.Operand.Closure.Archive
open ClaimCode.Operand.Closure.Archive.Descent

def Resources.start (res : Resources S k σ) {ν : Slots 2 29} (active : S.Active k ν)
    {C : Term 2} (ok : Proof localInputs (well (layer B) C)) (h : S.fact C) :
    Funded localInputs (layer B) (S.inside.tail 0) C (page k σ) source (Compiler.origin key)
      k (region k ν) (Descent.field ν (copiedFrame k)) (Descent.field ν copiedBody)
      (Descent.field ν (copiedValue k)) (Descent.field ν (copiedTree k))
      (Walk.var 1) Recover.fresh (arity body) body :=
  ⟨active,Pattern.exprProof (σ 0) (res.valid.valid 0) (pair k).page,ok,h,res.coverage,
    localData.conjRight.conjLeft⟩

def Resources.beginReady (res : Resources S k σ) {ν : Slots 2 29} (active : S.Active k ν) :=
  res.start active (Pattern.formProof res.valid.valid (ready k)) res.prepared

end Issued
end Trip
end Site
end Service
end Route
end TimeTravelZF.Arithmetic.Certificate.AnswerCode
