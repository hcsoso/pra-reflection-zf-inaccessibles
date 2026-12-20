import TimeTravelZF.BoundaryTISeedBankOnly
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

open TimeTravelZF.ReflectionEngine.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded renaming anchors → seedPair
open TimeTravelZF.ReflectionEngine.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded.Permit renaming rootFor → rootData, combined → priorGate
open Reindex (emptyFrame compiledTable)

open TimeTravelZF.Inaccessible.Induction.Provenance (intact importRows)
open Arithmetic.Stopping
variable {m : Nat}

open TimeTravelZF.ReflectionEngine.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded.Journal renaming filed → registered, add → addRecord, nil → noRecords
open TimeTravelZF.ReflectionEngine.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded.ArithmeticSeed renaming file → fileRecord
variable {scanner : Program 3}

open Labels.BankTrace
open TimeTravelZF.Inaccessible.Induction.Provenance (moving nextRow packetAt)
open TimeTravelZF.ReflectionEngine.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.BankTrace renaming begin → bankRoot, alignedAtStart → alignRoot
open TimeTravelZF.ReflectionEngine.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.BankTrace.Span renaming beginAt → spanRoot
variable {cfg : Header n} {src : Row n} {g v : Term n}

open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded.Zone renaming debitState → zoneDebit, roofAll → zoneRoofs

def archiveRoot (k : Nat) (pol : Program 3) (c a : Term n) :
    let src := Batch.Mixed.now k pol (Launch.root k c a) .zero
    Proof Δ (Region.Archive.state k src.log src.board) := by
  have e := (Batch.Mixed.startEq (Δ := Δ) k pol (Launch.root k c a)).eqTrans (Generate.seedEq _ _ _)
  exact Region.Archive.rewriteState (leftField (leftField (leftField e))) (rightField (leftField (leftField e)))
    (Region.Archive.roofs _ _ (Region.Archive.rootState k c a) 4)

def physical (k : Nat) (p b labels : Term n) :=
  Formula.conj (.conj (Region.Heights.state k p b) (Region.Archive.state k p b))
    (.conj (Reflexivity.onBoard k p b)
    (.conj (BankTrace.present k b)
    (.conj (Span.state k p b)
    (.conj (.conj (Travel.slot labels BankSeed.two Ledger.bank) (BankOnly.holds labels))
      (RowAnchor.state k labels p b)))))

def physicalRoot (M : Funded.Model) (pol : Program 3) (k : Nat) (a : Term n) :
    let g := M.input k a
    let src := Batch.Mixed.now k pol g .zero
    Proof Δ (physical k src.log src.board (Labels.initial k pol g)) := by
  let g := M.input k a
  have h := Batch.Mixed.beginSafe (Δ := Δ) k pol (.unary (M.fuel k) a) a
  have align := alignRoot (Δ := Δ) M k pol a
  have tags := Labels.seeded (Proof.conjLeft align)
  have span := spanRoot (Δ := Δ) M k pol a
  have pos := Proof.conjRight (Proof.conjRight span)
  exact .conjIntro (.conjIntro (Capped.beginAt _ _ _ _) (archiveRoot _ _ _ _))
    (.conjIntro (MixedDiagonal.beginAt _ _ _) (.conjIntro (bankRoot M k pol a)
    (.conjIntro span (.conjIntro (.conjIntro (BankTrace.replaceSlot tags (.conjRight align)) (BankOnly.initial tags))
      (RowAnchor.changeLabels tags (.conjIntro (.conjRight h)
        (.conjIntro (extendBound pos (incBound (fitOfGap (zeroAdd _))))
          (.conjIntro (Proof.conjLeft align).symmEq
            (.conjIntro (RowAnchor.seedBoard _ _) (RowAnchor.seedPages _ _))))))))))

def blanksTwo (labels : Term n) :
    Proof Δ (.eq (padLabels labels 2) (Labels.blanks labels (.unary .succ .one))) := by
  have one := (Labels.addBlank (Δ := Δ) labels .zero).eqTrans
    (mapTwo Arithmetic.Program.Batch.extend (.refl _) (Labels.noBlanks _))
  exact ((Labels.addBlank _ _).eqTrans (mapTwo Arithmetic.Program.Batch.extend (.refl _) one)).symmEq

def physicalCycle
    (args : Proof Δ (moving k cfg.budget table src.log src.board g u f x c v l))
    (old : Proof Δ (physical k src.log src.board labels)) :
    let dst := nextRow k cfg src c
    Proof Δ (physical k dst.log dst.board (padLabels labels 2)) := by
  have call := Proof.conjLeft args
  have recov := Proof.conjLeft call
  have page := Proof.conjRight (Proof.conjRight (Proof.conjRight recov))
  have link := ChoiceBatch.unpack (Proof.conjLeft (Proof.conjRight page))
  have credit := extendBound (Proof.conjRight call)
    (incBound (incBound (fitOfGap (zeroAdd _))))
  have pos := positiveOf (extendBound credit (incBound (fitOfGap (zeroAdd .one))))
  have guard := link.guards pos
  let q := packetAt cfg c
  have bank := Proof.conjRight (Proof.conjRight old)
  have extra := Proof.conjRight bank
  have tags := Proof.conjRight extra
  refine .conjIntro (.conjIntro (.impElim (Capped.roofAll _ _ _ _ _)
    (Capped.debitState (Region.Heights.travel guard (.conjLeft (.conjLeft old)))))
    (.impElim (zoneRoofs _ _ _ _ _) (zoneDebit (Region.Archive.travel guard (.conjRight (.conjLeft old)))))) ?_
  refine .conjIntro (afterDiagonal _ (Series.Dynamic.nextBoard _ _ _ _ .zero)) ?_
  exact .conjIntro (.impElim (BankTrace.roofAll _ _ _ _ _)
    (BankTrace.charge (BankTrace.trip _ q (.conjLeft bank))))
    (.conjIntro (.impElim (Span.roofAll _ _ _ _ _)
      (Span.debitState (Span.travel link.past q (.conjLeft extra))))
    (.conjIntro (.conjIntro (Travel.Birth.keep .zero (Travel.Birth.keep .zero (.conjLeft (.conjLeft tags))))
        (BankOnly.cycle (.conjRight (.conjLeft tags))))
      (RowAnchor.changeLabels (blanksTwo labels) (.impElim (RowAnchor.roofAll _ _ _ _ _ _)
        (RowAnchor.debitState (RowAnchor.travel guard (.conjRight tags)))))))

end TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded.ArithmeticSeed
