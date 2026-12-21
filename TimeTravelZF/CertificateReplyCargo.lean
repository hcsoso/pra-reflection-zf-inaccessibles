import TimeTravelZF.CertificateReplyFilter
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

def appendCargo {K : Formula n} (w f j : Term n)
    (data : Proof Δ (D.ready G))
    (old : Proof Δ (cargoWith J G.level G.budget G.table G.pages G.board labels tape log shelf))
    (journal : Proof Δ K) :
    Proof Δ (cargoWith K G.level G.budget G.table G.pages G.board labels tape
      (pushRow G D log w f j) (snoc shelf .zero)) := by
  have link := ChoiceBatch.unpack data.conjLeft
  have slot := link.past
  have clock := data.conjRight.conjRight.conjRight.conjLeft
  refine .conjIntro ?_ (.conjIntro (filter G D w f j old.conjRight.conjLeft)
    (SetBirth.extend (issuedRow G D log w f j) old.conjRight.conjRight))
  let t := issuedNote G D w j
  let r := reference log f .zero .zero .zero
  have old := old.conjLeft
  have noteEq := Proof.refl (Δ := Δ) t
  have pivot := Annotation.tail (Annotation.tail (Annotation.tail
    (Annotation.tail (Annotation.tail (Annotation.tail noteEq)))))
  have stamp := (mapOne .leftCode (mapOne .rightCode (Annotation.head pivot))).eqTrans
    (Birth.timeEq _ _ _)
  have pos := (Fresh.indexAt (Δ := Δ) t r).eqTrans ((mapOne .succ stamp).eqTrans clock.symmEq)
  have hit := (mapTwo Lists.lookup (.refl G.pages) pos).eqTrans slot
  have fields := Annotation.tail (Annotation.tail (Annotation.tail pivot))
  have ref := Annotation.head (Annotation.tail (Annotation.tail (Proof.refl (Δ := Δ) r)))
  have prior := Proof.conjLeft old
  have store := Proof.conjLeft prior
  have both := Proof.conjRight prior
  have more := Proof.conjRight old
  have tail := Proof.conjRight more
  have view := Store.fieldsAt (Proof.refl (Δ := Δ) (Links.target t r))
  have scope := (Proof.conjLeft (Proof.conjRight view)).eqTrans ref
  have inputs := (Proof.conjRight (Proof.conjRight view)).eqTrans (Annotation.tail fields)
  have empty : Proof Δ (Vault.checked G.level labels tape (snapshot G.level G.pages (Env.get G.pages (Saved.index (Links.target t r))))
      (Store.frameOf (Links.target t r)) .zero .zero .zero) :=
    .conjIntro (Inputs.initial _ _) (.conjIntro (Left.ReserveCheck.empty _ _) (Check.empty _ _ _))
  refine .conjIntro (.conjIntro (Store.appendTarget store (Grid.inside hit)
    (Store.retag (Annotation.head fields) ref (Annotation.tail fields) (.refl _)
      (Shelf.empty _ _ _ _ _ _ _ _))) (.conjIntro ?_ ?_))
    (.conjIntro journal
    (.conjIntro (Vault.Scan.append (.conjLeft store) (.conjLeft tail)
      (Vault.Scan.retag (.refl _) (.refl _) scope inputs (.refl _) empty))
      (Credit.add (t := t) (.conjRight tail) ?_ r)))
  · exact Book.append (.conjLeft store) (.conjLeft both) (Book.retag scope inputs (.refl _)
      (.conjIntro (Ledger.Physical.empty _) (TreeCheck.empty _ _)))
  · exact ArithmeticReturn.append (t := t) (r := r) (.conjRight both) (Annotation.head (Proof.refl r))
      (ArithmeticReturn.cast ref (Annotation.tail fields) Deep.empty)
  · have tag := whichAt (Δ := Δ) G D w j
    exact .impIntro (.impIntro (.absurd (.impElim (large j 4 (by decide))
      ((PRA.under _ (PRA.under _ tag.symmEq)).eqTrans assumeEq))))

end NumericalReply
end TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded.ArithmeticSeed