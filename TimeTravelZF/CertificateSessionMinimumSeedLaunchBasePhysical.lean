import TimeTravelZF.CertificateSessionMinimumSeedLaunchSites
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


open History.Generate History.Generate.Command.Launch
namespace BaseProof

def align (k : Nat) (policy : Program 3) (c a : Term n) :
    Proof Δ (BankSeed.aligned Labels.seedTags (Batch.Mixed.now k policy (Launch.root k c a) .zero).log) := by
  have eq := (Batch.Mixed.startEq (Δ := Δ) k policy (Launch.root k c a)).eqTrans (Generate.seedEq _ _ _)
  exact BankSeed.rewrite (leftField (leftField (leftField eq))) (alignStage _ _ _ 4)

def data (k : Nat) (policy : Program 3) (c a : Term n) :
    BankSeed.Facts Δ k (amount c) (Batch.Mixed.now k policy (Launch.root k c a) .zero).board := by
  have eq := (Batch.Mixed.startEq (Δ := Δ) k policy (Launch.root k c a)).eqTrans (Generate.seedEq _ _ _)
  exact (stageFacts _ _ _ 4).change (rightField (leftField (leftField eq)))

def bank (k : Nat) (policy : Program 3) (c a : Term n) :
    Proof Δ (BankTrace.present k (Batch.Mixed.now k policy (Launch.root k c a) .zero).board) := by
  have h := data (Δ := Δ) k policy c a
  have raw := Prefix.Check.ordinary .zero h.hi h.insert
  exact BankTrace.found (.conjIntro h.hi (.conjIntro (leftField raw) (leftField (rightField raw))))

def span (k : Nat) (policy : Program 3) (c a : Term n) :
    let src := Batch.Mixed.now k policy (Launch.root k c a) .zero
    Proof Δ (Span.state k src.log src.board) := by
  have e := (Batch.Mixed.startEq (Δ := Δ) k policy (Launch.root k c a)).eqTrans (Generate.seedEq _ _ _)
  exact Span.replace (leftField (leftField (leftField e))) (rightField (leftField (leftField e)))
    (Span.seriesState _ _ 4 (Span.rootState k _ a))
def physical (pol : Program 3) (k : Nat) (c a : Term n) :
    let g := Launch.root k c a
    let src := Batch.Mixed.now k pol g .zero
    Proof Δ (physical k src.log src.board (Labels.initial k pol g)) := by
  let g := Launch.root k c a
  have h := Batch.Mixed.beginSafe (Δ := Δ) k pol c a
  have align := align (Δ := Δ) k pol c a
  have tags := Labels.seeded (Proof.conjLeft align)
  have span := span (Δ := Δ) k pol c a
  have pos := Proof.conjRight (Proof.conjRight span)
  exact .conjIntro (.conjIntro (Capped.beginAt _ _ _ _) (archiveRoot _ _ _ _))
    (.conjIntro (MixedDiagonal.beginAt _ _ _) (.conjIntro (bank k pol c a)
    (.conjIntro span (.conjIntro (.conjIntro (BankTrace.replaceSlot tags (.conjRight align)) (BankOnly.initial tags))
      (RowAnchor.changeLabels tags (.conjIntro (.conjRight h)
        (.conjIntro (extendBound pos (incBound (fitOfGap (zeroAdd _))))
          (.conjIntro (Proof.conjLeft align).symmEq
            (.conjIntro (RowAnchor.seedBoard _ _) (RowAnchor.seedPages _ _))))))))))


end BaseProof

end TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded.ArithmeticSeed
