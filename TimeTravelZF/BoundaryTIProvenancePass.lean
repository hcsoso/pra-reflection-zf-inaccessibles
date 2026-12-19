import TimeTravelZF.BoundaryTIProvenanceConfirm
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

def nextRow (k : Nat) (cfg : Header n) (src : Row n) (c : Term n) :=
  advancePair k cfg (targetRow k cfg src c)

def advanced (k : Nat) (cfg : Header n) (src : Row n) (c : Term n) :=
  let dst := nextRow k cfg src c
  Formula.conj (History.ready k cfg dst)
    (.conj (.eq dst.grade .one)
      (.conj (.eq (.binary (game k).legal cfg.budget dst.tape) .one)
        (.eq (.binary Inaccessible.proper src.tape dst.tape) .one)))

def properBoth (k : Nat) (cfg : Header n) (src : Row n) (c : Term n) :
    Proof Δ (.eq (.binary Inaccessible.proper src.tape (nextRow k cfg src c).tape) .one) := by
  have base : Proof Δ (History.extendsBy src.tape src.tape .zero) :=
    .conjIntro (dropZero _) (addZero _).symmEq
  have one := History.extendTape (act := .travel) (k := k)
    (a := Sequence.Journey.addr (keyDot (receiver c)) (markDot (receiver c))
      (markDot (receiver c)) (Annotation.origin (receiver c)))
    (.refl (targetRow k cfg src c).tape) base
  exact properDistance (History.extendTape (act := .draw) (k := k)
    (a := Series.Dynamic.batchCode .one) (.refl (nextRow k cfg src c).tape) one)

def afterSite (k : Nat) (cfg : Header n) (src : Row n) (c tab g : Term n) :=
  landing k cfg (targetRow k cfg src c) tab g

def afterPair (k : Nat) (cfg : Header n) (src : Row n) (c : Term n) :=
  issuedPair k cfg (targetRow k cfg src c)

def finance (tab : Term n)
    (budget : Proof Δ (Internal.lower cfg.budget (.numeral (Tower.grade T + 2))))
    (old : Proof Δ (intact test T g)) (funds : Proof Δ (solvent test g))
    (h : Proof Δ (enabledAt k cfg src c A)) :
    Proof Δ (.conj (advanced k cfg src c)
      (supplyAt test T (afterSite k cfg src c tab g) (afterPair k cfg src c) g (Tower.grade A))) := by
  let dst := targetRow k cfg src c
  have info := Proof.conjRight h
  have fuel := Proof.conjRight (Proof.conjRight info)
  have credit := positiveOf (extendBound fuel (incBound (fitOfGap (zeroAdd _))))
  have safe := progress (cfg := cfg) (src := dst) (k := k) (.conjLeft (.conjLeft h)) credit
  have pair := allocate cfg.budget tab dst.log g (.conjLeft info) (.conjLeft (.conjRight info))
  exact .conjIntro (.conjIntro (.conjLeft safe) (.conjIntro (.refl _)
    (.conjIntro (.conjLeft (.conjRight safe)) (properBoth k cfg src c))))
    (.conjIntro (.conjIntro old (.conjIntro budget pair))
      (.conjIntro funds (debitReserve cfg dst (k := k) (t := .numeral (Tower.grade A)) fuel)))

end TimeTravelZF.Inaccessible.Induction.Provenance
