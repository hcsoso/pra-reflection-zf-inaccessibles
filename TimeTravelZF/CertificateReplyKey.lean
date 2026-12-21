import TimeTravelZF.CertificateReplyIssue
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

def issuedKey (j : Term n) := plus (.numeral 10) (.unary .succ j)

def different (j : Term n) (m i : Nat) (lt : i ≤ m) :
    Proof Δ (Formula.eq (plus (.numeral m) (.unary .succ j)) (.numeral i)).neg := by
  match m, i with
  | 0, 0 =>
    exact .impIntro (.impElim (.succNotZero j)
      ((zeroAdd _).symmEq.eqTrans assumeEq))
  | m+1, 0 =>
    exact .impIntro (.impElim (.succNotZero _)
      ((succAdd (.numeral m) _).symmEq.eqTrans assumeEq))
  | m+1, i+1 =>
    refine .impIntro (.impElim (PRA.under _ (different j m i (Nat.le_of_succ_le_succ lt))) ?_)
    have q := (succAdd (Δ := Formula.eq (plus (.numeral (m+1)) (.unary .succ j))
      (.numeral (i+1)) :: Δ) (.numeral m) (.unary .succ j)).symmEq.eqTrans assumeEq
    exact (predSucc _).symmEq.eqTrans ((mapOne .pred q).eqTrans (predSucc _))

def large (j : Term n) (i : Nat) (lt : i ≤ 10) :
    Proof Δ (Formula.eq (issuedKey j) (.numeral i)).neg := different j 10 i lt

def issuedNote (G : Site n) (D : PairData n) (w j : Term n) :=
  Initial.memo G.level G.budget D.key D.mark D.page D.first D.second (receiver (issuedKey j) w) .zero

def issuedRow (G : Site n) (D : PairData n) (log w f j : Term n) :=
  Links.target (issuedNote G D w j) (reference log f .zero .zero .zero)

def pushRow (G : Site n) (D : PairData n) (log w f j : Term n) :=
  snoc log (issuedRow G D log w f j)

def frame (G : Site n) (D : PairData n) (w j : Term n) :
    Proof Δ (.eq (Annotation.frame (issuedNote G D w j)) (receiver (issuedKey j) w)) := by
  have p := Annotation.tail (Annotation.tail (Annotation.tail (Annotation.tail
    (Proof.refl (Δ := Δ) (issuedNote G D w j)))))
  have b := Annotation.tail (Annotation.tail (Annotation.tail (Annotation.tail p)))
  exact Annotation.head (Annotation.tail b)

def whichAt (G : Site n) (D : PairData n) (w j : Term n) :
    Proof Δ (.eq (which (Annotation.frame (issuedNote G D w j))) (issuedKey j)) :=
  (mapOne .leftCode (mapOne .pred ((mapOne .leftCode (frame G D w j)).eqTrans
    (pairFields.left _ _)))).eqTrans (headEq _ _)

def mode (G : Site n) (D : PairData n) (w j : Term n) :
    Proof Δ (.eq (Service.mode (issuedNote G D w j)) (issuedKey j)) := by
  have e := (whichAt (Δ := Δ) G D w j).eqTrans (succAdd (.numeral 9) _)
  exact (mapThree .ifZero e (.refl _) (.refl _)).eqTrans
    ((succBranch _ _ _).eqTrans (whichAt G D w j))

def source (G : Site n) (D : PairData n) (log w f j : Term n) :
    Proof Δ (.eq (sourceF (issuedRow G D log w f j)) f) :=
  (Annotation.head (Annotation.tail (Proof.refl (issuedRow G D log w f j)))).eqTrans
    (sourceEq _ _ _ _ _)

def key (G : Site n) (D : PairData n) (log w f j : Term n) :
    Proof Δ (.eq (Provenance.key (issuedRow G D log w f j)) (issuedKey j)) :=
  (mapOne .leftCode (mapOne .pred (mapOne .leftCode
    (Proof.conjLeft (Store.fieldsAt (.refl (issuedRow G D log w f j))))))).eqTrans (whichAt G D w j)

end NumericalReply
end TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded.ArithmeticSeed