import TimeTravelZF.BoundaryTIProvenanceCost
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

def upperPrice (same : Proof Δ (compatible f (quoted Signed.Term.var A)))
    (h : Proof Δ (Internal.lower N (.numeral (Tower.grade A + 1)))) :
    Proof Δ (Internal.lower N (required f)) := by
  have upper := Proof.conjRight (Loaded.quoteRank (Δ := Δ) (ArithTransfer.numeric Signed.Term.var A))
  rw [Tower.grade_eq] at upper
  exact replaceBound (.refl _) (mapOne .succ (Proof.conjRight same)).symmEq
    (extendBound h (incBound upper))

def lowerPrice (same : Proof Δ (compatible f (quoted Signed.Term.var A)))
    (h : Proof Δ (Internal.lower N (required f))) :
    Proof Δ (Internal.lower N (.numeral (Tower.grade A + 1))) := by
  have lower := Proof.conjLeft (Loaded.quoteRank (Δ := Δ) (ArithTransfer.numeric Signed.Term.var A))
  rw [Tower.grade_eq] at lower
  exact extendBound (replaceBound (.refl _) (mapOne .succ (Proof.conjRight same)) h)
    (incBound lower)

def maintain {i : Nat} {g w z : Term n} (G : Tower.Site n) (D : Tower.PairData n)
    (A : Signed.Formula) (old : Proof Δ (solvent test g))
    (h : Proof Δ (Internal.lower (Frame.fuel D.page) (.numeral (Tower.grade A)))) :
    Proof Δ (solvent test (Tower.write G D g w Signed.Term.var z i A).log) := by
  match A with
  | .atom _ => exact old
  | .neg B =>
    exact deposit old (10+(i+3)) G.level G.budget D.key D.mark D.first D.second w
      (upperPrice (A := B) (Links.formulaEq (.refl _)) h)
  | .conj B C =>
    have left := maintain (i := i+2) (w := w) (z := fst z) G D B old
      (extendBound h (Raise.numeralLe _ _ (Nat.le_max_left _ (Tower.grade C))))
    exact maintain (i := i+2+(Answers.table B).length) (w := w) (z := snd z) G D C left
      (extendBound h (Raise.numeralLe _ _ (Nat.le_max_right (Tower.grade B) _)))
  | .ex B =>
    rw [Tower.write,Transfer.Matrix.underVar]
    exact maintain G D B old h
termination_by structural A

def debitReserve (cfg : Header n) (src : Row n)
    (h : Proof Δ (Internal.lower (Frame.fuel src.board) (.unary .succ t))) :
    Proof Δ (Internal.lower (Frame.fuel (issuedPair k cfg src).page) t) := by
  have saved := Roofs.control (Δ := Δ) k cfg.budget src.log (debit src.board) .zero
  have ctl := saved.eqTrans (Merge.controlEq (.refl (debit src.board)))
  have pos := positiveOf (extendBound h (incBound (fitOfGap (zeroAdd _))))
  exact Ordinary.spend ((Proof.impElim (zeroCases _) pos).eqTrans
    (mapOne .succ ((mapOne .leftCode ctl).eqTrans (pairFields.left _ _)).symmEq)) h

end TimeTravelZF.Inaccessible.Induction.Provenance
