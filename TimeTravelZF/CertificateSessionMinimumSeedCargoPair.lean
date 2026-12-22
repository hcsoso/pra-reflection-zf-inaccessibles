import TimeTravelZF.CertificateSessionMinimumSeedLaunchBaseAvailable
set_option autoImplicit false
namespace TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded.ArithmeticSeed
open Arithmetic Arithmetic.Program PRLogic PRA Stopping
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal Script.Scan TreeScan Lowering
open TreeScan.Travel TreeScan.Travel.Grid TreeScan.Travel.Agreement
open ProofTree ProofTree.Depth Ledger Inputs Inputs.Archive Inputs.Archive.Links
open Replay Replay.SetReply Replay.SetReply.Ticket
open Replay.SetReply.Ticket.MobilePair
open Travel (snoc)
open TimeTravelZF.Inaccessible.Induction.Transfer
variable {n k : Nat} {Δ : List (Formula n)}
variable {N table p b log labels tape y f x c ctx xs cs z u l a d shelf : Term n}

open TimeTravelZF.Inaccessible.Induction (NumericBridge.Position)
open TimeTravelZF.Inaccessible.Induction.NumericBridge (Tower.price)
open Travel.Funding (required)
open ObjectWalk (DiagonalRead.accepts)
variable {T : Signed.Formula} {ts : List (Term n)}


open History.Generate History.Generate.Command.Launch
open Reindex (emptyFrame compiledTable)
namespace BaseProof

def seedPair (k : Nat) (pol : Program 3) (c a : Term n) :
    let g := Launch.root k c a
    let src := Batch.Mixed.now k pol g .zero
    Proof Δ (pairAtLevel k (header g).budget src.log src.board (keyAtRoot k g) (marker k g)
      (priorBoard k g) (header g).height (tickAt k g 2) (tickAt k g 3)) := by
  let g := Launch.root k c a
  let h := header g
  have raw := (Batch.Mixed.startEq (Δ := Δ) k pol g).eqTrans (Generate.seedEq _ _ _)
  have fields := leftField (leftField raw)
  have link := ChoiceBatch.register k h.budget h.archive h.base h.height 2
    (leftField fields) (rightField fields)
  have next := Series.next (Δ := Δ) k h.budget h.archive h.base h.height 2
  have clock : Proof Δ (.eq (tickAt k g 3) (.unary .succ (tickAt k g 2))) :=
    Target.appendSize _ _
  have saved := batchControl (Δ := Δ) k h.budget h.archive h.base h.height 3
  have base : Proof Δ (.eq (controls h.base) (pair (.unary .succ (fuel0 g)) (pin0 g))) :=
    controlEq (.refl _)
  have free := (rightField (saved.eqTrans base)).eqTrans
    (readRoot k c a).pin
  exact .conjIntro link (.conjIntro next (.conjIntro next
    (.conjIntro clock (.conjIntro free (MixedDiagonal.beginAt k pol g)))))
end BaseProof
end TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded.ArithmeticSeed
