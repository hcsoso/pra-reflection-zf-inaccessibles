import TimeTravelZF.CertificateRouteScreenPrice
set_option autoImplicit false
namespace TimeTravelZF.Inaccessible.Induction.Provenance
open Arithmetic Arithmetic.Program PRLogic PRA PRA.Specialize
open Aux Aux.Replay.Numeric Aux.Replay.Numeric.Internal Script.Scan TreeScan Lowering
open TreeScan.Library TreeScan.Travel TreeScan.Travel.Agreement
open ProofTree.Depth Inputs Inputs.Archive Inputs.Archive.Links
open Inputs.Archive.Links.Cert.Vault.Correspondence (agreement)
open Inaccessible.Deduction.Permanent.Merge.Reserve.History (numberSubst)
open NumericBridge (Matches quoted)
open NumericBridge renaming Position → Occurs
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Store (frameOf)
variable {n m : Nat} {Δ : List (Formula n)} {w z x y t g : Term n}
variable {xs : List (Term n)} {i j d : Nat} {A T : Signed.Formula}
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Transfer.Dest renaming inspect → oldTest, sites → oldSites
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded (field stamp logged fieldEq entryAt)
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall (reference sourceEq)
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Store (fieldsAt)
open Answers
variable {test : Program 1}
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy
open ProofTree.Depth NumericBridge
variable {G : Tower.Site n} {u f c : Term n}
open Track.Batch (noteAt refAt)
open Inputs
variable {R : Formula n}
variable {D : Tower.PairData n}
open TimeTravelZF.Inaccessible.Deduction.Permanent
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch (Roofs.execute)
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply (snapshot)
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Service.Least (Initial.physicalPair)
open Stopping
variable {k : Nat} {N p b a l r : Term n}
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch (Roofs.write Roofs.tick)
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Service.Least
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History (Header Row ready)
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate (Command.pointer)
variable {tab : Term n} {cfg : Header n} {src : Row n}
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch
open Deduction Permanent.Merge.Reserve
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth (pageFuel)
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth (Loaded.quoteRank)
open Nested.Shelf.Store (pageOf)
open Travel.Funding (required)
variable {v q : Term n}
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected (identifyPage)
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection (Service.mode Service.large Service.Regular.clear)
open Nested.Shelf (note)
open Cert.Vault.Special.Support.Check (which)


def whichDynamic (keyOk : Proof Δ (.eq (key (address c)) t)) :
    Proof Δ (.eq (which (Annotation.frame (receiver c))) t) := by
  let pkt := fst (Cert.pointer c)
  have e := Proof.conjLeft (fieldsAt (Δ := Δ) (.refl (Links.target (noteAt pkt) (refAt pkt))))
  exact (mapOne .leftCode (mapOne .pred (mapOne .leftCode e.symmEq))).eqTrans keyOk

def restoredPinDynamic (q : Term n) (call : Proof Δ (returning k N tab g src u f x c))
    (keyOk : Proof Δ (.eq (key (address c)) (.unary .succ (.unary .succ t)))) :
    Proof Δ (.eq (pointer (restored k src.board c q)) .zero) := by
  have recov := Proof.conjLeft call
  have pin := Proof.conjRight (Proof.conjRight (Proof.conjRight (Proof.conjRight (Proof.conjRight recov))))
  have e := whichDynamic keyOk
  have mode : Proof Δ (.eq (Service.mode (receiver c)) (.unary .succ (.unary .succ t))) :=
    (mapThree .ifZero e (.refl _) e).eqTrans (succBranch _ _ _)
  have bad : Proof Δ (Formula.eq (Service.mode (receiver c)) .one).neg := by
    refine .impIntro ?_
    have h := (PRA.under (Formula.eq (Service.mode (receiver c)) .one) mode.symmEq).eqTrans assumeEq
    exact .impElim (.succNotZero t) (((predSucc _).symmEq.eqTrans (mapOne .pred h)).eqTrans (predSucc _))
  have free := Service.Regular.clear pin bad
  exact (mapOne .rightCode (Merge.controlEq (Merge.outputEq _ _ _ _))).eqTrans free

def restoredPinOffset (q : Term n) (call : Proof Δ (returning k N tab g src u f x c))
    (keyOk : Proof Δ (.eq (key (address c)) (plus (.numeral 10) t))) :
    Proof Δ (.eq (pointer (restored k src.board c q)) .zero) := by
  have h := (succAdd (Δ := Δ) (.numeral 9) t).eqTrans
    (mapOne .succ (succAdd (.numeral 8) t))
  exact restoredPinDynamic q call (keyOk.eqTrans h)

def restoredFuelDynamic (q : Term n) (call : Proof Δ (returning k N tab g src u f x c))
    (cost : Proof Δ (Internal.lower (pageBalance (address c)) t)) :
    Proof Δ (Internal.lower (Frame.fuel (restored k src.board c q)) t) := by
  have recov := Proof.conjLeft call
  have page := Proof.conjRight (Proof.conjRight (Proof.conjRight recov))
  have e := Proof.conjLeft (identifyPage (src := src) (Proof.conjLeft page)
    (Proof.conjLeft (Proof.conjRight page)))
  have ctl := Merge.controlEq (Merge.outputEq (Δ := Δ) k (pivot c) src.board q)
  have read := (mapOne .leftCode (mapOne .rightCode (mapOne .rightCode e))).eqTrans
    ((pageFuel k _).eqTrans (mapOne .leftCode ctl).symmEq)
  exact replaceBound ((balanceAt _ _).eqTrans read) (.refl _) cost

end TimeTravelZF.Inaccessible.Induction.Provenance
