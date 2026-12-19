import TimeTravelZF.BoundaryTIProvenanceRespond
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

def moveDestination {P V : Term n}
    (shift : Nested.links G.level G.budget G.pages G.board P V)
    (live : Inputs.Archive.Link G.budget (snapshot G.level G.pages G.board) (snapshot G.level P V))
    (dir : Track.Batch.Directed (snapshot G.level G.pages G.board) (snapshot G.level P V))
    (high : Track.Batch.Directed (rise (snapshot G.level G.pages G.board)) (rise (snapshot G.level P V)))
    (h : Proof Δ (Tower.destination G u f x c)) :
    Proof Δ (Tower.destination {G with pages := P, board := V} u f x c) := by
  have recov := Proof.conjLeft h
  have call := ByTable.keepCaller live dir high (Proof.conjLeft recov)
  have rest := Proof.conjRight recov
  have page := Proof.conjRight (Proof.conjRight rest)
  have link := shift (ChoiceBatch.unpack (Proof.conjLeft (Proof.conjRight page)))
  exact .conjIntro (.conjIntro call (.conjIntro (.conjLeft rest)
    (.conjIntro (.conjLeft (.conjRight rest))
      (.conjIntro (.conjLeft call) (.conjIntro link.give (.conjRight (.conjRight page)))))))
    (.conjRight h)

def transit (G : Tower.Site n) (u f x c a l : Term n) :=
  Formula.conj (Tower.destination G u f x c)
    (Nested.archived G.level G.budget G.table G.pages G.board G.log G.bound u f a l)

def bill (G : Tower.Site n) := { G with board := debit G.board }

def roof (G : Tower.Site n) (flag : Term n) :=
  { G with pages := Deduction.Target.savedPage G.pages G.board,
           board := Series.Dynamic.put G.level G.budget G.pages G.board flag }

open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply
def chargeTransit (h : Proof Δ (transit G u f x c a l)) :
    Proof Δ (transit (bill G) u f x c a l) := by
  refine .conjIntro (moveDestination (G := G) (P := G.pages) (V := debit G.board)
    (fun link => link.pay) (Preserve.debitLink _ _ _ _) (Preserve.debitDirected _ _ _) ?_ (.conjLeft h))
    (Nested.pay (.conjRight h))
  change Track.Batch.Directed _ (rise (Preserve.paid G.level G.pages G.board))
  rw [Preserve.riseSnapshot,Preserve.risePaid]
  exact Preserve.debitDirected _ _ _

def roofTransit (flag : Term n) (h : Proof Δ (transit G u f x c a l)) :
    Proof Δ (transit (roof G flag) u f x c a l) := by
  let e := Term.binary (Machine.upperEdges G.level) G.board .zero
  refine .conjIntro (moveDestination (G := G) (P := Deduction.Target.savedPage G.pages G.board)
    (V := (roof G flag).board) (fun link => link.add flag .zero .one e)
    (Preserve.keepLive _ _ _ _ _ _ _ _ _) (Preserve.directed _ _ _ _ _ _ _ _) ?_ (.conjLeft h))
    (Nested.draw flag .zero .one e (.conjRight h))
  change Track.Batch.Directed _ (rise (Preserve.current G.level G.budget G.pages G.board flag .zero .one e))
  rw [Preserve.riseSnapshot,Preserve.riseCurrent]
  exact Preserve.directed _ _ _ _ _ _ _ _

end TimeTravelZF.Inaccessible.Induction.Provenance
