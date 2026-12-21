import TimeTravelZF.CertificateJournalPay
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
set_option maxHeartbeats 1800000


open Arithmetic.Certificate.Parameter (Procedure ArithmeticRow Slot)
open Provenance.Restart.Cutoff.Guarded (SeedRoom join)
open Provenance.Restart.Cutoff.Guarded.Entries (extendLog)
open Provenance.Restart.Cutoff.Guarded.Entries.Variable (encodeEntry)
open Arithmetic.Certificate.Symbolic (journal inspector)
namespace Checked
variable {S : Arithmetic.Certificate.Parameter.Slot 2} {fuel : Program 1}

open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve
open Path.Retain
open Outer.Numeric Outer.Numeric.DownLeaf
open Arithmetic.Certificate.Parameter.Slot (formulaPeak)
variable {Γ : List (Formula 17)} {test : Program 1}

def live : Formula 17 := Env.live request.key (Env.obj (.var 7))
def ceiling : Formula 17 := Internal.lower (.var 0) (.unary .succ (required (.var 8)))
def freeAt (k : Nat) := clean (world k) (.var 8)
  (Env.obj (receiver (issuedKey (.var 9)) (.var 7))) (.var 7)
def shape : Term 17 := tagTerm 8 (.var 8)
def output (k : Nat) :=
  let r := allocate (world k) request (.var 6) (.var 7) (.var 8) (issuedKey (.var 9))
  Tower.Runtime.leaf (.var 7) shape r.value r.pointer
def validAt (k : Nat) := validOutput (world k) (.var 13) (.var 14) (next k) (.var 7) shape (output k)
def physicalLaw (k : Nat) :=
  Formula.imp (request.ready (world k)) (.imp live (.imp ceiling (.imp (freeAt k)
    (.conj (extendsLog (.var 6) (next k)) (validAt k)))))

def physicalProof (k : Nat) : Proof [] (physicalLaw k) := by
  refine .impIntro (.impIntro (.impIntro (.impIntro ?_)))
  let Ξ := [freeAt k,ceiling,live,request.ready (world k)]
  have data : Proof Ξ (request.ready (world k)) :=
    .logical (.premise (.succ (.succ (.succ .zero))))
  have env : Proof Ξ live := .logical (.premise (.succ (.succ .zero)))
  have cash : Proof Ξ ceiling := .logical (.premise (.succ .zero))
  have ok : Proof Ξ (freeAt k) := .logical (.premise .zero)
  have v := Tower.Runtime.issue (G := world k) (D := request) (labels := .var 13)
    (w := .var 7) (f := .var 8) (.var 6) (issuedKey (.var 9)) data env cash ok
  exact .conjIntro v.conjLeft (.conjIntro v.conjRight
    (protect (world k) request (.var 6) (.var 7) (.var 8) (.var 9)))

structure Room (k : Nat) (S : Arithmetic.Certificate.Parameter.Slot 2) : Prop where
  seed : SeedRoom k S
  cargo : formulaPeak (cargoLaw k) < S.arity
  payment : formulaPeak (debitLaw k) < S.arity
  physical : formulaPeak (physicalLaw k) < S.arity

def physical (room : Room k S) (data : Procedure S Γ (request.ready (world k)))
    (env : Procedure S Γ live) (budget : Procedure S Γ ceiling) (free : Procedure S Γ (freeAt k)) :
    Procedure S Γ (.conj (extendsLog (.var 6) (next k)) (validAt k)) := by
  have v := Procedure.fixed (slot := S) (Γ := Γ) Term.var (physicalProof k) room.physical
  rw [Formula.subst_var] at v
  exact (((v.impElim data).impElim env).impElim budget).impElim free

end Checked
end NumericalReply
end TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded.ArithmeticSeed
