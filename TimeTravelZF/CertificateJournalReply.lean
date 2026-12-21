import TimeTravelZF.CertificateJournalPhysical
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

def stockAt (k : Nat) (test fuel : Program 1) (scanner : Program 3) :=
  stock (world k) test fuel scanner (.var 16) (.var 13) (.var 14) (.var 6) (.var 15)

def result (k : Nat) (test fuel : Program 1) (scanner : Program 3) :=
  outcome (world k) test fuel scanner (.var 16) (.var 13) (.var 14) (.var 6) (next k)
    (Travel.snoc (.var 15) .zero) (.var 7) shape (output k)

def answer (room : Room k S)
    (old : Procedure S Γ (stockAt k test fuel scanner))
    (data : Procedure S Γ (request.ready (world k)))
    (env : Procedure S Γ live) (price : Procedure S Γ paid)
    (budget : Procedure S Γ ceiling) (free : Procedure S Γ (freeAt k)) :
    Procedure S Γ (result k test fuel scanner) := by
  let gt := room.seed.wide
  let growth := physical room data env budget free
  let credit := pay (test := test) gt room.payment old.conjLeft price
  let cargo := advance (fuel := fuel) (scanner := scanner) room.seed room.cargo data old.conjRight
  exact join gt growth.conjLeft (join gt (join gt credit cargo) growth.conjRight)

def obligation (k : Nat) (test fuel : Program 1) (scanner : Program 3) :=
  Formula.conj (stockAt k test fuel scanner) (.conj (request.ready (world k))
    (.conj live (.conj paid (.conj ceiling (freeAt k)))))

def law (k : Nat) (test fuel : Program 1) (scanner : Program 3) :=
  Formula.imp (obligation k test fuel scanner) (result k test fuel scanner)

def respond (room : Room k S) (test fuel : Program 1) (scanner : Program 3) :
    Procedure S [] (law k test fuel scanner) := by
  let A := obligation k test fuel scanner
  have h : Procedure S [A] A := .logical (.premise .zero)
  let t := h.conjRight.conjRight
  let r := t.conjRight.conjRight
  exact .impIntro (answer room h.conjLeft h.conjRight.conjLeft t.conjLeft
    t.conjRight.conjLeft r.conjLeft r.conjRight)

end Checked
end NumericalReply
end TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded.ArithmeticSeed
