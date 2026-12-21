import TimeTravelZF.CertificateReplyProtection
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

open TimeTravelZF.Inaccessible.Induction.NumericBridge
open TimeTravelZF.Inaccessible.Induction.Provenance (siteAt)
open Travel (slot)
open Cert.Vault.Special
open Target (savedPage)
variable {J : Formula n} {P B : Term n}


open TimeTravelZF.Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded.Dynamic (cargoAt)


namespace NumericalReply
open Tower (Site PairData)
open Tower.Runtime
open TimeTravelZF.Inaccessible.Induction
open Service.Least
open Cert.Vault.Special.Support.Check (which)
variable {G : Site n} {D : PairData n} {j w t g h s v : Term n}
set_option maxHeartbeats 450000

open Permit

def notSet (G : Site n) (D : PairData n) (log w f j : Term n) :
    Proof Δ (SetLog.applies (issuedRow G D log w f j)).neg := by
  let H := SetLog.applies (issuedRow G D log w f j)
  have a : Proof (H :: Δ) H := .logical (.premise .zero)
  have sh := SetLog.shape a
  have shape := sh.conjRight.conjRight.conjRight
  have e := PRA.under H (whichAt (Δ := Δ) G D w j).symmEq
  have exclude (i : Nat) (lt : i ≤ 10) :
      Proof (H :: Δ) (Formula.eq (which (Annotation.frame (issuedNote G D w j))) (.numeral i)).neg :=
    .impIntro (.impElim (large j i lt) ((PRA.under _ e).eqTrans assumeEq))
  exact .impIntro (.impElim (exclude 5 (by decide))
    (.impElim (.impElim shape.conjLeft (exclude 3 (by decide))) (exclude 4 (by decide))))

def filter (G : Site n) (D : PairData n) (w f j : Term n)
    (old : Proof Δ (filtered G.level G.budget G.pages G.board labels log)) :
    Proof Δ (filtered G.level G.budget G.pages G.board labels (pushRow G D log w f j)) := by
  let t := issuedNote G D w j
  let r := reference log f .zero .zero .zero
  have m := mode (Δ := Δ) G D w j
  refine .conjIntro (SetLog.skip old.conjLeft (notSet G D log w f j))
    (PageTest.append old.conjRight (Collect.install (t := t) (r := r) (.refl _) ?_))
  refine .impIntro (.conjIntro ?_ (.conjIntro ?_ ?_))
  all_goals
    refine .impIntro (.absurd (.impElim (large j _ ?_)
      ((PRA.under _ (PRA.under _ m.symmEq)).eqTrans assumeEq)))
    decide

end NumericalReply
end TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded.ArithmeticSeed