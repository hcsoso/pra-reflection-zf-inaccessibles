import TimeTravelZF.CertificateSessionMinimumSeedNumberMigrationConstruct
import TimeTravelZF.CertificateSessionMinimumSeedNumberAgreeValues
import TimeTravelZF.CertificateSessionMinimumSeedNumberAgreePaired
import TimeTravelZF.CertificateSessionMinimumStandard

set_option autoImplicit false
namespace TimeTravelZF.Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded.Dynamic
open Arithmetic Arithmetic.Program PRLogic PRA PRA.Specialize Arithmetic.Certificate.Parameter
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open TreeScan TreeScan.Travel
open Inaccessible.Deduction.Permanent.Merge.Reserve
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Replay.SetReply.Ticket.MobilePair.Left.Register (clock papers clauses localData)
open Service (dispatch test symbolicGate byCases constant deny retain retainSmall reflexive stopLaw)
variable {n : Nat} {Δ : List (Formula n)} {slot : Slot 2}
variable {a t u v j table : Term n}
set_option maxHeartbeats 1600000

namespace Session
variable {D : Session}

open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Block (tickets updatesAt)
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Service renaming emitAt → runAt, update → replyAt
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch renaming tagged → taggedWord
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch renaming switchAt → selectTag
namespace PhysicalLaunch
variable {d : Nat}

open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.Numeric
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Service
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Block (roofTicket)
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode renaming branch → queueBranch
open ScanTable.FixedLookup.NumberGate (fires combine evaluateGate off toGate quiet)
set_option maxRecDepth 8192
set_option pp.maxSteps 150


open History History.Generate History.Generate.Command
open Script.Scan TreeScan.Travel.Grid TreeScan.Travel.Agreement TreeScan.Travel.Agreement.ProofTree Stopping
open Inputs Inputs.Archive Inputs.Archive.Links
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected
variable {i g b l r sz : Term n} {selector rest back : Program 3}

open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Block (roofEq)
open TagChoice (pairOrder)
variable {tags : List Nat}

variable {f reply minF minR : Program 3}
open TimeTravelZF.RestartEngine.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Mixed renaming check → checks
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded.Permit.Collect.Shared.Reentry
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Replay.SetReply.Ticket.MobilePair.Left.Register renaming pack → returnWord
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded.ArithmeticSeed renaming rows → seedRows
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Replay.SetReply.Ticket.MobilePair
open Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy (padLabels)
variable {k : Nat} {p : Program 2} {leaf : Program 3}

open Lowering
open TreeScan.Library.Encode (val)
open Source.Quote (num form)
open TimeTravelZF.Inaccessible.Induction.Transfer
open ScanTable.FixedLookup.NumberGate (args)
namespace NumberSite

open Arithmetic.Certificate
open Migration
namespace Fabric
variable {x y z c h r l o w : Term n}
set_option maxHeartbeats 600000

open DynamicSite (headAt body subtree)
open Migration.Clause (useClause)
variable {N p₀ b₀ log labels tape : Term n}
variable {σ : Fin 7 → Term n}
set_option linter.unusedSimpArgs false

open Pattern (Slots)
open ClaimCode.Path.ArithmeticRead (direct directValid)
open Switch
open DynamicSite (model)
open Template (HistoryRow)
open Scan Assembly
variable {S T : Slot 2} {s t : DynamicSite}
variable {L : HistoryInduction.Language} {Γ : List (Formula 2)} {W G : Term 2}
variable {p q : Triple 2} {gt : 3 < d}
namespace Step
namespace AuxFold.Numeric
open Agree.Paired (plan machine result)
open SeedDescent.DepthFold (reads six singleEq doubleEq leafEq unaryEq bothEq)
variable {m i a : Term n}
variable (lt : 4 < d)

def close {j : Nat} (h : Proof Δ (SeedDescent.DepthFold.reads (Agree.Paired.machine lt) m i (cons (.numeral j) x)
    (plan lt).rules.termStep a)) :
    Proof Δ (.eq (Agree.Paired.result lt m i (cons (.numeral j) x)) a) :=
  SeedDescent.DepthFold.close (takeSucc _ _ _ _
    ((SeedDescent.DepthFold.here _ _ _ _).eqTrans (nodeEq _ _)) h)

def variableAt (m i x : Term n) :
    Proof Δ (.eq (Agree.Paired.result lt m i (cons (.numeral 0) x))
      ((plan lt).variableAt.subst (six m i x x x x))) := by
  refine Proof.eqTrans ?_ (singleEq (plan lt).variableAt m i x x x)
  apply close lt
  refine SeedDescent.DepthFold.hit _ 0 ?_
  exact SeedDescent.DepthFold.leafEq (plan lt).rules.variableAt (Agree.Paired.machine lt) m i (.numeral 0) x

def literal (m i x : Term n) :
    Proof Δ (.eq (Agree.Paired.result lt m i (cons (.numeral 1) x))
      ((plan lt).literal.subst (six m i x x x x))) := by
  refine Proof.eqTrans ?_ (singleEq (plan lt).literal m i x x x)
  apply close lt
  refine SeedDescent.DepthFold.skip (i := 0) (j := 1) (by decide) _ ?_
  refine SeedDescent.DepthFold.hit _ 1 ?_
  exact SeedDescent.DepthFold.leafEq (plan lt).rules.literal (Agree.Paired.machine lt) m i (.numeral 1) x

def successor (m i x : Term n) :
    Proof Δ (.eq (Agree.Paired.result lt m i (cons (.numeral 2) x))
      ((plan lt).successor.subst (six m i x x (Agree.Paired.result lt m i x) x))) := by
  refine Proof.eqTrans ?_ (singleEq (plan lt).successor m i x (Agree.Paired.result lt m i x) x)
  apply close lt
  refine SeedDescent.DepthFold.skip (i := 0) (j := 2) (by decide) _ ?_
  refine SeedDescent.DepthFold.skip (i := 1) (j := 2) (by decide) _ ?_
  refine SeedDescent.DepthFold.hit _ 2 ?_
  exact SeedDescent.DepthFold.unaryEq (plan lt).rules.successor (Agree.Paired.machine lt) m i (.numeral 2) x

def plus (m i x y : Term n) :
    Proof Δ (.eq (Agree.Paired.result lt m i (cons (.numeral 3) (Travel.pair x y)))
      ((plan lt).plus.subst (six m i x y (Agree.Paired.result lt m i x) (Agree.Paired.result lt m i y)))) := by
  refine Proof.eqTrans ?_ (doubleEq (plan lt).plus m i x y (Agree.Paired.result lt m i x) (Agree.Paired.result lt m i y))
  apply close lt
  refine SeedDescent.DepthFold.skip (i := 0) (j := 3) (by decide) _ ?_
  refine SeedDescent.DepthFold.skip (i := 1) (j := 3) (by decide) _ ?_
  refine SeedDescent.DepthFold.skip (i := 2) (j := 3) (by decide) _ ?_
  refine SeedDescent.DepthFold.hit _ 3 ?_
  exact SeedDescent.DepthFold.bothEq (plan lt).rules.plus (Agree.Paired.machine lt) m i (.numeral 3) x y

def times (m i x y : Term n) :
    Proof Δ (.eq (Agree.Paired.result lt m i (cons (.numeral 4) (Travel.pair x y)))
      ((plan lt).times.subst (six m i x y (Agree.Paired.result lt m i x) (Agree.Paired.result lt m i y)))) := by
  refine Proof.eqTrans ?_ (doubleEq (plan lt).times m i x y (Agree.Paired.result lt m i x) (Agree.Paired.result lt m i y))
  apply close lt
  refine SeedDescent.DepthFold.skip (i := 0) (j := 4) (by decide) _ ?_
  refine SeedDescent.DepthFold.skip (i := 1) (j := 4) (by decide) _ ?_
  refine SeedDescent.DepthFold.skip (i := 2) (j := 4) (by decide) _ ?_
  refine SeedDescent.DepthFold.skip (i := 3) (j := 4) (by decide) _ ?_
  exact SeedDescent.DepthFold.bothEq (plan lt).rules.times (Agree.Paired.machine lt) m i (.numeral 4) x y
end AuxFold.Numeric
end Step
end Fabric
end NumberSite

end PhysicalLaunch
end Session
end Dynamic
end TimeTravelZF.Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded


