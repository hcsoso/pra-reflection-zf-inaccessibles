import TimeTravelZF.CertificateDestinationNumerical

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.AnswerCode
open Program Stopping Coding PRLogic PRA Scan Assembly
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open Template (Row HistoryRow pairMove)
open Walk (Action)
variable {n : Nat} {Δ : List (Formula n)} {w g a b t x y p : Term n}
variable {L : HistoryInduction.Language} {f : Program 1}
set_option maxHeartbeats 450000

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



open Provenance.Restart.Cutoff.Guarded.Dynamic (subL subR)
open ClaimCode.Path.ArithmeticRead (direct directValid)
open Template (Alignment.specializePlain)
open ClaimCode.Path.ArithmeticRead renaming direct → canonical

open Template.Bundle (Family front)
open Provenance.Restart.Cutoff.Guarded
open Provenance.Restart.Cutoff.Guarded.Dynamic
open Inaccessible.Deduction.Permanent.Merge.Reserve
open Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command
open Provenance
variable {slot : Slot 2} {q : Fin 4 → Term 2}



open Inaccessible.Deduction.Permanent (addMove)
open TreeScan.Travel (fst snd pair)
open TreeScan.Travel.Inputs

def arrivalTape (k : Nat) (s c : Term n) :=
  let r := Provenance.receiver c
  addMove k (Inaccessible.Deduction.Permanent.Merge.firstTape k s
    (Annotation.keyDot r) (Annotation.markDot r) (Annotation.markDot r) (Annotation.origin r))
    .draw (Inaccessible.Deduction.Permanent.Series.Dynamic.batchCode .one)

theorem arrivalEq (k : Nat) (cfg : History.Header n) (src : History.Row n) (c : Term n) :
    (nextRow k cfg src c).tape = arrivalTape k src.tape c := rfl

theorem receiverSub (f : Fin n → Term m) (c : Term n) :
    (Provenance.receiver c).subst f = Provenance.receiver (c.subst f) := by
  let read {j : Nat} (z : Term j) :=
    fst (fst (snd (snd (snd (.unary .leftCode (.unary .pred z))))))
  change (read c).subst f = read (c.subst f)
  simp only [read,fst,snd,Term.subst_unary]

theorem arrivalSub (f : Fin n → Term m) (k : Nat) (s c : Term n) :
    (arrivalTape k s c).subst f = arrivalTape k (s.subst f) (c.subst f) := by
  simp only [arrivalTape,Inaccessible.Deduction.Permanent.Merge.firstTape,
    Inaccessible.Deduction.Sequence.Journey.addr,addMove,Inaccessible.Deduction.Source.cell,
    Inaccessible.Deduction.Action.tag,Annotation.keyDot,Annotation.markDot,Annotation.origin,
    TreeScan.Travel.pair,TreeScan.Travel.fst,TreeScan.Travel.snd,Term.subst_binary,Term.subst_unary,receiverSub,
    Inaccessible.Deduction.Permanent.Series.Dynamic.batchCode,Term.subst_one,Term.subst_zero]

theorem tapeMap (D : Session) (p a table t : Term m) :
    (advancedRow D.k).tape.subst (D.transitMap p a table t) =
      (nextRow D.k (History.header (startInput D.fuel D.k p)) (D.row a t)
        (Frozen.pairState (D.row a t) t).receiverTree).tape := by
  unfold advancedRow
  rw [arrivalEq,arrivalSub,arrivalEq]
  rfl

end Issued
end Trip
end Site
end Service
end Route
end TimeTravelZF.Arithmetic.Certificate.AnswerCode