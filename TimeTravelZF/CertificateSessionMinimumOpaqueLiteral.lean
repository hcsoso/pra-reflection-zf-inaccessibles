import TimeTravelZF.CertificateSessionMinimumOpaque
import TimeTravelZF.CertificateSessionMinimumLegacyLiteral
set_option autoImplicit false
namespace TimeTravelZF.Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded.Dynamic
open Arithmetic Arithmetic.Program PRLogic PRA PRA.Specialize Arithmetic.Certificate.Parameter
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open TreeScan TreeScan.Travel
open Inaccessible.Deduction.Permanent.Merge.Reserve
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Replay.SetReply.Ticket.MobilePair.Left.Register (clock papers clauses localData modeAt)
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
open Legacy (binary binaryEq liftTest)

def source (D : Session) (A : Aux.F) : Head :=
  ⟨Minimum.Gate.code A, liftTest (virtual (channels A)), MinimumBody.physical (channels A),
    liftTest (entry D A).next, (entry D A).resume⟩

def lifted (f : Program 2) (a t : Term n) :
    ArithmeticRow Δ (.eq (.ternary (liftTest f) a t .zero) (.binary f a t)) :=
  let σ := triple a t .zero
  .binaryApp f (.project σ 0) (.project σ 1)

def atTest (gt : 3 < slot.arity) (D : Session) (A : Aux.F) (a t : Term n) :
    Procedure slot Δ (.eq (.ternary (source D A).check a t .zero) (result (channels A) t)) :=
  .chainEq gt (.small gt (lifted _ a t)) (virtualEq gt (channels A) a t)

def ofRestart (gt : 3 < slot.arity) (lt : Slot.formulaPeak Procedure.fieldSchema < slot.arity)
    (A : Aux.F)
    (bound : Slot.formulaPeak (Legacy.linked (Minimum.Gate.code A) (entry D A) (.var (n := 1) 0)) < slot.arity)
    (body : RestartAt slot D a table t (entry D A)) :
    Procedure slot Δ (witness D a table t (source D A)) := by
  let g := packed D.fuel D.k a
  let i := Term.unary .succ (clock t)
  let v := reg D.k D.policy g i
  refine join gt (.impIntro ?_) (join gt ?_ (.impIntro (.impIntro (.impIntro (.impIntro ?_)))))
  · let Γ := Formula.eq (.unary (Minimum.Gate.code A) (Frozen.callAddress t)) .one :: Δ
    have row := (Legacy.literal (Δ := Γ) D A t bound).impElim (.logical (.premise .zero))
    exact .chainEq gt (atTest gt D A a t)
      ((read gt lt (channels A) (context t) (trees t) (target t)).conjLeft.impElim row)
  · exact .chainEq gt (physicalEq gt lt (channels A) i v v t g) (.symm gt (atTest gt D A a t))
  · let Γ := evidence D a t (entry D A).resume :: hit (source D A) a t :: modeAt 2 t ::
      D.waitingState a table t :: Δ
    have yes : Procedure slot Γ (.eq (result (channels A) t) .one) :=
      .chainEq gt (.symm gt (atTest gt D A a t))
      (.logical (.premise (.succ .zero)))
    have matchRow := (read gt lt (channels A) (context t) (trees t) (target t)).conjRight.impElim yes
    have done := body (Γ := Γ) (.logical (.premise (.succ (.succ (.succ .zero)))))
      (.logical (.premise (.succ (.succ .zero)))) matchRow (.logical (.premise .zero))
    exact CommandProof.transport (D := D) (a := a) (table := table) (t := t) gt
      (.small gt ((binaryEq (liftTest (entry D A).next) a t).eqTrans (lifted _ a t))) done

end Opaque
end MinimumBody
end Session
end Dynamic
end TimeTravelZF.Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded
