import TimeTravelZF.BoundaryTIProvenanceReturn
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
open TreeScan.Travel.Grid
open Nested.Shelf (levelAt amountAt historyA historyB)
open Travel.Inputs.Annotation (keyDot markDot)
open History.Insertion (callRow recallReady)
open ProofTree.Move (proofAt)

def targetRow (k : Nat) (cfg : Header n) (src : Row n) (c : Term n) :=
  let z := Cert.pointer c
  let s := receiver c
  callRow k cfg src (keyDot s) (markDot s) (pivot c) (Annotation.origin s)
    (levelAt z) (Nested.Shelf.first z) (Nested.Shelf.second z) (amountAt z)
    (historyA z) (historyB z)

def packetAt (cfg : Header n) (c : Term n) :=
  let z := Cert.pointer c
  let s := receiver c
  Travel.fields (Merge.dot (levelAt z) .one (Nested.Shelf.first z) (amountAt z) (historyA z))
    (Merge.dot (levelAt z) .one (Nested.Shelf.second z) (amountAt z) (historyB z))
    (Merge.dot (levelAt z) .one (Nested.Shelf.first z) cfg.budget (indices (Annotation.origin s)))
    (Annotation.origin s) (markDot s)

def arrive (old : Proof Δ (History.ready k cfg src))
    (grade : Proof Δ (.eq src.grade .one))
    (call : Proof Δ (returning k cfg.budget tab g src u f x c)) :
    Proof Δ (History.ready k cfg (targetRow k cfg src c)) := by
  have recov := Proof.conjLeft call
  have page := Proof.conjRight (Proof.conjRight (Proof.conjRight recov))
  have credit := extendBound (Proof.conjRight call)
    (incBound (incBound (fitOfGap (zeroAdd _))))
  exact recallReady old (.conjLeft (.conjRight page)) credit grade

def returnCap (cfg : Header n) (call : Proof Δ (returning k cfg.budget tab g src u f x c)) :
    Proof Δ (Internal.lower (Merge.cap (packetAt cfg c)) (required f)) := by
  have shape := Proof.conjLeft (Proof.conjRight (Proof.conjLeft (Proof.conjLeft call)))
  have enough := replaceBound (.refl _) (mapOne .succ (mapOne .succ (Proof.conjRight shape)))
    (Proof.conjRight call)
  let z := Cert.pointer c
  let s := receiver c
  have eq := Merge.paidFields (Δ := Δ)
    (Merge.dot (levelAt z) .one (Nested.Shelf.second z) (amountAt z) (historyB z))
    (Merge.dot (levelAt z) .one (Nested.Shelf.first z) cfg.budget (indices (Annotation.origin s)))
    (Annotation.origin s) (markDot s)
    (Merge.Reserve.amount (levelAt z) (Nested.Shelf.first z) (amountAt z) (historyA z))
  exact replaceBound (mapOne .pred eq).symmEq (.refl _) (prevAllowance enough)

def arrival (k : Nat) (cfg : Header n) (src : Row n) (c : Term n) :=
  let dst := targetRow k cfg src c
  Formula.conj (History.ready k cfg dst)
    (.conj (.eq (.binary (game k).legal cfg.budget dst.tape) .one)
      (.eq (.binary Inaccessible.proper src.tape dst.tape) .one))

def travel (old : Proof Δ (History.ready k cfg src))
    (grade : Proof Δ (.eq src.grade .one))
    (call : Proof Δ (returning k cfg.budget tab g src u f x c)) :
    Proof Δ (arrival k cfg src c) := by
  have dst := arrive old grade call
  exact .conjIntro dst (.conjIntro (Permanent.legal (.conjLeft dst))
    (properSnoc src.tape (Source.cell Action.travel.tag
      (Sequence.Journey.addr (keyDot (receiver c)) (markDot (receiver c))
        (markDot (receiver c)) (Annotation.origin (receiver c))))))

end TimeTravelZF.Inaccessible.Induction.Provenance
