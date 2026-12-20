import TimeTravelZF.CertificateReturnQueue

set_option autoImplicit false
namespace TimeTravelZF.Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded
open Arithmetic Arithmetic.Program PRLogic Arithmetic.Certificate.Parameter
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open TreeScan.Travel
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command
open TimeTravelZF.RestartEngine.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Mixed renaming check → checks
variable {n m k : Nat} {Δ : List (Formula n)} {b g c a idx : Term n} {pol : Program 3}

open Deduction Deduction.Permanent Deduction.Permanent.Merge.Reserve
open History History.Generate Launch.BankSeed.Numerals
open PRA PRA.Specialize TreeScan TreeScan.Travel.Grid Stopping
variable {s r z : Term n} {slot : Slot 2}
set_option maxHeartbeats 4000000
open TimeTravelZF.RestartEngine.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller renaming strategy → runningPolicy, run → queueRun
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Block (tickets updatesAt)
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Prepare (router)
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule (selectCode)
open TimeTravelZF.RestartEngine.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Block renaming queued → queueAt
open Frozen (launchQueue selector commandAt contents)
open Inaccessible.Induction.Transfer.Funded (Model Packed.input Packed.fuel)
variable {run back : Program 3}

namespace Return

def membersForm (x y z : Term n) :=
  Formula.imp (.eq z .one) (.conj (Internal.lower z .one)
    (.conj (Travel.mem (TreeScan.push x (TreeScan.push y .zero)) x)
      (Travel.mem (TreeScan.push x (TreeScan.push y .zero)) y)))

def membersSchema : Formula 3 :=
  membersForm (.var 0) (.var 1) (.var 2)

def membersProof (x y z : Term n) : Proof [] (membersForm x y z) := by
  refine .impIntro (.conjIntro ?_ (.conjIntro (memHead _ _) (memTail _ (memHead _ _))))
  have e : Proof [.eq z .one] (.eq z .one) := .logical (.premise .zero)
  exact fitOfGap ((addZero _).eqTrans e.symmEq)

def members (lt : Slot.formulaPeak (membersSchema) < slot.arity)
    (x y z : Term n) : Procedure slot Δ (membersForm x y z) := by
  let σ : Fin 3 → Term n := (Fin.cases x (Fin.cases y (Fin.cases z Fin.elim0)))
  have h : Procedure slot Δ ((membersSchema).subst σ) :=
    .fixed σ (membersProof _ _ _) lt
  simp only [membersSchema,membersForm,Internal.lower,Travel.mem,TreeScan.push,Term.subst_one,Term.subst_zero,Formula.subst,
    Term.subst_binary,Term.subst] at h
  exact h

def supply {A B : Formula n} (gt : 3 < slot.arity) (h : Procedure slot Δ A) :
    Procedure slot Δ (.imp A.neg B) :=
  .impElim (.small gt (.impIntro (.impIntro (.absurd
    (.impElim (.logical (.premise .zero)) (.logical (.premise (.succ .zero)))))))) h

end Return
end TimeTravelZF.Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded
