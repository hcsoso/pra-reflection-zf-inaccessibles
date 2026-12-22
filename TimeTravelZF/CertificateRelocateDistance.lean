import TimeTravelZF.CertificateRelocateAt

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





set_option maxHeartbeats 1500000


open Uniform.Fields (exprSub)

open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded.ArithmeticSeed (physical)
open Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy (padLabels)


variable {ν : Slots 2 29} {t₀ p₀ : Term 2}

open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Replay.SetReply.Ticket.MobilePair.Left.Register (clock papers clauses localData)
def certifiedLaw (D : Session) (gt : 3 < slot.arity)
    (p base a table t prev : Term m) :
    let cfg := History.header (startInput D.fuel D.k p)
    let dst := D.row a t
    let tree := (Frozen.pairState dst t).receiverTree
    Procedure slot [] (.imp (D.certified p base a table t prev)
      (.eq (.binary Inaccessible.proper prev (nextRow D.k cfg dst tree).tape) .one)) := by
  intro cfg dst tree
  have h : Procedure slot [D.certified p base a table t prev] (D.certified p base a table t prev) :=
    .logical (.premise .zero)
  let distance := h.conjLeft.conjLeft.conjRight.conjLeft
  exact .impIntro ((Distance.afterReturn gt D.k cfg dst tree prev (clock t)).impElim distance)

def certifiedEdge (D : Session) (paid : S.Paid slot) (gt : 3 < slot.arity)
    (width : Slot.formulaPeak (Transit.issueLaw D.k) < slot.arity)
    (v : Admissible localInputs τ (layer B)) (p base a table t prev : Term m)
    (start : Proof localInputs (.eq (slot.expr (τ 0) prev) (q 0)))
    (cert : S.fact (slot.form τ (D.certified p base a table t prev))) :
    let slots := patch paid (slot.plug τ (D.transitMap p a table t))
    HistoryRow L localInputs (layer B) (S.inside.tail 0)
      ((Family.plain (Δ := localInputs) (Family.transition D.k)).atArgs
        (front (postArgs D.k slots 28) q)) := by
  intro slots
  let ok := paid.address.good
  let law := S.applyProcedure v ok (certifiedLaw D gt p base a table t prev)
  let proper := applyFact ok v law cert
  let b := issueBounds D.k width
  let endEq := alignedTape (σ := slots) (τ := τ) D p a t b.2 (.refl _) (.refl _)
  exact fromMarkedEdge b.1 start endEq (Row.history proper L)

end Issued
end Trip
end Site
end Service
end Route
end TimeTravelZF.Arithmetic.Certificate.AnswerCode