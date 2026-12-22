import TimeTravelZF.CertificateSessionMinimumRestartCheck
import TimeTravelZF.CertificateSessionMinimumCapacity
import TimeTravelZF.CertificateSessionMinimumOpaqueLiteral
import TimeTravelZF.CertificateSessionMinimumRestartEntry
import TimeTravelZF.CertificateSessionMinimumFrameTransfer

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


namespace Opaque.Restart
open Arithmetic.Certificate MinimumFold
open AmbientData (decoder)
open AmbientData.FramePack (readSlot)
open Aux.Replay.Numeric (formulaCode)
open Stopping (two)
open Pattern (eval)

def param := Term.var (n := 2) 1
variable {m d : Nat} {a table t : Term m}

structure Ready (D : Session) (m d : Nat) : Prop where
  seed : SeedRoom D.k (readSlot m d param)
  ret : Guarded.Return.Room D.k (readSlot m d param)
  sizes : minimumWidth D.k ≤ d

def rendered (d : Nat) (D : Session) (a table t : Term m) (A : Aux.F) :=
  (readSlot m d param).form ((decoder m).slots param) (witness D a table t (source D A))

def row (L : HistoryInduction.Language) (ok : Ready D m d) (a table t : Term m) (A : Aux.F) :
    Template.HistoryRow L [] (.unary (decoder m).width param) (.unary (decoder m).context param)
      (rendered d D a table t A) := by
  have r := uniformRoom (slot := readSlot m d param) ok.sizes
  have h := ofRestart (D := D) (a := a) (table := table) (t := t) (Δ := [])
    ok.seed.wide ok.ret.fields A (r.link A)
    (restartEntry ok.seed ok.ret A (r.rows A) (r.resume A))
  exact (Template.Row.history
    (h.run (AmbientData.FramePack.good m d param) ((decoder m).env param)
      ((decoder m).scope param)) L).context ((decoder m).scopeEq param)

def Generates (L : HistoryInduction.Language) (ok : Ready D m d) (a table t : Term m)
    (R : Program 2) :=
  ∀ (A : Aux.F) (p : Nat), R.eval (two (formulaCode A) p) =
    eval (two (formulaCode A) p) (row L ok a table t A).code

theorem checked (P : Scheme) (hw : P.width = (decoder m).width)
    (hc : P.context = (decoder m).context) (ok : Ready D m d)
    (a table t : Term m) (R : Program 2) (A : Aux.F) (p : Nat)
    (code : R.eval (two (formulaCode A) p) =
      eval (two (formulaCode A) p) (row P.language ok a table t A).code)
    (render : eval (two (formulaCode A) p) (rendered d D a table t A) =
      eval (two (formulaCode A) p) (P.witness (.var 0) param)) :
    (Candidate.check P R).eval (two (formulaCode A) p) = 1 := by
  let r := row P.language ok a table t A
  refine Candidate.certified P R _ p ⟨r.code,?_⟩ code render
  rw [hw,hc]
  exact r.check

theorem individual (P : Scheme) (hw : P.width = (decoder m).width)
    (hc : P.context = (decoder m).context) (ok : Ready D m d)
    (a table t : Term m) (A : Aux.F) (p : Nat)
    (render : eval (two (formulaCode A) p) (rendered d D a table t A) =
      eval (two (formulaCode A) p) (P.witness (.var 0) param)) :
    (Candidate.check P (Inputs.Test.term (row P.language ok a table t A).code)).eval
      (two (formulaCode A) p) = 1 :=
  checked P hw hc ok a table t _ A p rfl render

end Opaque.Restart
end MinimumBody
end Session
end Dynamic
end TimeTravelZF.Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded
