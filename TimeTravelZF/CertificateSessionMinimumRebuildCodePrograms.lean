import TimeTravelZF.CertificateSessionMinimumOpaqueLiteral
import TimeTravelZF.CertificateSessionMinimumRebuildCodeTrees

set_option autoImplicit false
namespace TimeTravelZF.Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded.Dynamic
open Arithmetic Arithmetic.Program PRLogic PRA PRA.Specialize Arithmetic.Certificate.Parameter
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open TreeScan TreeScan.Travel
open Inaccessible.Deduction.Permanent.Merge.Reserve
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Replay.SetReply.Ticket.MobilePair.Left.Register (clock papers clauses localData)
variable {n : Nat} {Δ : List (Formula n)} {slot : Slot 2}
variable {a t u v j table : Term n}
set_option maxHeartbeats 4000000

namespace Session
variable {D : Session}

open TimeTravelZF.RestartEngine.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Mixed renaming check → checks
open History History.Generate History.Generate.Command
open Arithmetic.Certificate.Parameter.Slot (packedCost)
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded.Permit
set_option maxRecDepth 8000
open Inputs Inputs.Archive Inputs.Archive.Links
open Collect.Shared.Reentry
open Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy (padLabels)

open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded.ArithmeticSeed renaming rows → seedRows
open Travel.Agreement Travel.Agreement.ProofTree.Depth.Ledger
open Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf
open Launch.BankSeed.Numerals.Batch.Supply renaming snapshot → boardView

open Collect.Shared (Output)

open Arithmetic.Certificate.FamilyCode renaming left → takeL, right → takeR
open CommandProof (pages message)

namespace MinimumBody


namespace Opaque
open Arithmetic.Certificate
open Arithmetic.Certificate.GateCode (Generates)
open Arithmetic.Certificate.MinimumRebuildCode (Produces)
open Scan (cons)
open Pattern (consEval numeralEval)
open Inaccessible.Induction.Transfer
open Legacy (liftTest)
set_option pp.maxSteps 180

theorem unaryGen {f : Aux.F → Program 1} (hf : Generates f) :
    Generates (fun A => Test.term (Term.unary (n := n) (f A) .zero)) :=
  Produces.compiled (Produces.unary hf (Produces.fixed _))

theorem selectorGen : Generates (fun A => selector (channels A)) := by
  have q := unaryGen (n := 2) (f := fun A => (channels A).question) GateCode.question
  have r := unaryGen (n := 2) (f := fun A => (channels A).receiver) GateCode.receiver
  have p := unaryGen (n := 2) (f := fun A => (channels A).parameters) GateCode.parameters
  unfold MinimumBody.selector MinimumBody.schema MinimumBody.hit MinimumBody.row
  simp only [Test.code]
  exact Generates.meet (Generates.equal (Generates.fixed _) q)
    (Generates.meet (Generates.fixed _) (Generates.meet (Generates.fixed _)
      (Generates.equal (Generates.fixed _) (Generates.term (Generates.fixed _) r
        (Generates.term (Generates.fixed _) (Generates.fixed _) p)))))

theorem checkGen (D : Session) : Generates (fun A => (source D A).check) := by
  simp only [source,liftTest,virtual]
  exact Generates.binary (Generates.binary selectorGen (Generates.fixed _) (Generates.fixed _))
    (Generates.fixed _) (Generates.fixed _)

theorem physicalGen (D : Session) : Generates (fun A => (source D A).physical) := by
  simp only [source,MinimumBody.physical]
  exact Generates.binary selectorGen (Generates.fixed _) (Generates.fixed _)

theorem nextTerm (D : Session) (a t : Term n) :
    Produces (fun A => next D A a t) := by
  simp only [next,minimumOutput,Output.encode,Replay.SetReply.Ticket.MobilePair.Left.Register.pack]
  exact Produces.paired (Produces.fixed _)
    (Produces.paired (Produces.fixed _)
      (Produces.paired (Produces.paired (Produces.joined Produces.goal (Produces.tagged 8 Produces.goal))
        (Produces.fixed _)) (Produces.paired (Produces.certs _ _ _ _ _)
          (Produces.paired Produces.goal (Produces.fixed _)))))

theorem nextGen (D : Session) : Generates (fun A => (source D A).next) :=
  Generates.binary (Produces.compiled (nextTerm D (.var 0) (.var 1)))
    (Generates.fixed _) (Generates.fixed _)

theorem resumeGen (D : Session) : Generates (fun A => (source D A).resume) :=
  Produces.programResume D.k

end Opaque
end MinimumBody
end Session
end Dynamic
end TimeTravelZF.Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded
