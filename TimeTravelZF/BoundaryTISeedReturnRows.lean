import TimeTravelZF.BoundaryTISeedOrdinary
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

open TimeTravelZF.Inaccessible.Induction.NumericBridge (Tower.destination)
open TimeTravelZF.Inaccessible.Induction.Provenance (exitRule permitted)
open Service.Regular.Refill (repack)
open Track.Batch (noteAt refAt images)
variable {w r : Term n} {M : Funded.Model}

def rebuilt (w f x c : Term n) := denialTree w f x (repack (Cert.pointer c))
def twin (x y : Term n) := TreeScan.push x (TreeScan.push y .zero)

def receiverValid
    (call : Proof Δ (Tower.destination ⟨k,N,table,p,b,log,size log⟩ w f x c))
    (safe : Proof Δ (exitRule M c)) :
    Proof Δ (Loaded.valid k N table p b log labels tape w (Exit.neg f) x (rebuilt w f x c)) := by
  have h := Proof.conjLeft call
  have details := Proof.conjRight h
  have fact := Proof.conjRight details
  have page := Proof.conjRight (Proof.conjRight fact)
  have data : Proof Δ (Nested.data k N p b (size log) (Cert.pointer c)) :=
    .conjIntro (.conjLeft details) (.conjIntro (.conjLeft fact) (.conjIntro (.conjLeft page)
      (.conjIntro (.conjRight page) (.conjRight call))))
  exact denialOk (Nested.leaf (.conjLeft h) data) (TimeTravelZF.Inaccessible.Induction.Provenance.permitted k safe)

def pairRows {v l : Term n}
    (call : Proof Δ (Tower.destination ⟨k,N,table,p,b,log,size log⟩ w f x c))
    (safe : Proof Δ (exitRule M c))
    (arg : Proof Δ (Loaded.valid k N table p b log labels tape w f v l)) :
    Proof Δ (rows k N table p b log labels tape w (twin (Exit.neg f) f)
      (twin x v) (twin (rebuilt w f x c) l)) :=
  insert (insert (empty _ _ _ _ _ _ _ _ _) arg) (receiverValid call safe)

def findDenial (f x y : Term n) :
    Proof Δ (.eq (Inputs.pick (twin (Exit.neg f) f) (twin x y) (Exit.neg f)) x) :=
  Saved.Dependencies.Scope.pickFirst _ _ _ _

def findPositive (f x y : Term n) :
    Proof Δ (.eq (Inputs.pick (twin (Exit.neg f) f) (twin x y) f) y) :=
  (mapTwo getDefault (.refl _) (Exit.posMiss _ (Exit.negDifferent f))).eqTrans
    ((Env.next _ _ _).eqTrans (Saved.Dependencies.Scope.pickFirst _ _ _ _))

def receiverKey (w f x c l : Term n) :
    Proof Δ (.eq (selectedKey (twin (Exit.neg f) f) (twin (rebuilt w f x c) l) f)
      (repack (Cert.pointer c))) :=
  Annotation.tail (Annotation.tail (Annotation.tail
    ((mapOne .leftCode (mapOne .pred (findDenial f (rebuilt w f x c) l))).eqTrans (headEq _ _))))

end TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded.ArithmeticSeed
