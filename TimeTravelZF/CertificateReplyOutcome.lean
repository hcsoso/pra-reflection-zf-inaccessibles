import TimeTravelZF.CertificateReplyJournal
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

open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve
open Path.Retain
open Outer.Numeric Outer.Numeric.DownLeaf
variable {fuel test : Program 1}

def stock (G : Site n) (test fuel : Program 1) (scanner : Program 3)
    (a labels tape log shelf : Term n) :=
  Formula.conj (Provenance.solvent test log)
    (cargoAt fuel scanner a G.level G.budget G.table G.pages G.board labels tape log shelf)

def validOutput (G : Site n) (labels tape log w f : Term n) (o : Output n) :=
  Formula.conj (stable G labels log w f o)
    (protectedTree G.level labels tape (snapshot G.level G.pages G.board) w f o.value o.tree)

def outcome (G : Site n) (test fuel : Program 1) (scanner : Program 3)
    (a labels tape log next shelf w f : Term n) (o : Output n) :=
  Formula.conj (extendsLog log next)
    (.conj (stock G test fuel scanner a labels tape next shelf)
      (validOutput G labels tape next w f o))

def respond (j : Term n)
    (old : Proof Δ (stock G test fuel scanner a labels tape log shelf))
    (data : Proof Δ (D.ready G)) (env : Proof Δ (Env.live D.key (Env.obj w)))
    (page : Proof Δ (Internal.lower (Frame.fuel D.page) (required f)))
    (budget : Proof Δ (Internal.lower G.budget (.unary .succ (required f))))
    (free : Proof Δ (clean G f (Env.obj (receiver (issuedKey j) w)) w)) :
    let r := allocate G D log w f (issuedKey j)
    Proof Δ (outcome G test fuel scanner a labels tape log (pushRow G D log w f j)
      (snoc shelf .zero) w (tagTerm 8 f) (Tower.Runtime.leaf w (tagTerm 8 f) r.value r.pointer)) := by
  have output := Tower.Runtime.issue (labels := labels) log (issuedKey j) data env budget free
  exact .conjIntro output.conjLeft (.conjIntro
    (.conjIntro (deposit (D := D) G w j old.conjLeft page) (cargo w f j data old.conjRight))
    (.conjIntro output.conjRight (protect G D log w f j)))

end NumericalReply
end TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded.ArithmeticSeed