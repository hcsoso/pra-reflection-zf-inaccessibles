import TimeTravelZF.CertificateJournalStored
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
open Provenance (solvent pageBalance)
open Arithmetic.Certificate.Parameter.Slot (formulaPeak)
variable {Γ : List (Formula 17)} {test : Program 1}

def item (k : Nat) := issuedRow (world k) request (.var 6) (.var 7) (.var 8) (.var 9)
def paid : Formula 17 := Internal.lower (Frame.fuel (.var 3)) (required (.var 8))
def debit (k : Nat) := Internal.lower (pageBalance (item k)) (required (sourceF (item k)))
def debitLaw (k : Nat) := Formula.imp paid (debit k)

def debitProof (k : Nat) : Proof [] (debitLaw k) :=
  .impIntro (replaceBound (balance (world k) request (.var 6) (.var 7) (.var 8) (.var 9)).symmEq
    (mapOne .succ (mapOne gradeCode (source (world k) request (.var 6) (.var 7) (.var 8) (.var 9)))).symmEq
    (.logical (.premise .zero)))

def pay (gt : 3 < S.arity) (cap : formulaPeak (debitLaw k) < S.arity)
    (old : Procedure S Γ (solvent test (.var 6))) (page : Procedure S Γ paid) :
    Procedure S Γ (solvent test (next k)) := by
  have law : Procedure S Γ (debitLaw k) := by
    have v := Procedure.fixed (slot := S) (Γ := Γ) Term.var (debitProof k) cap
    rw [Formula.subst_var] at v
    exact v
  refine Provenance.Restart.Cutoff.Guarded.Register.append (x := item k) gt ?_ old
  rw [Provenance.atBalance]
  exact .impElim (.small gt (.impIntro (.impIntro (.logical (.premise (.succ .zero))))))
    (law.impElim page)

end Checked
end NumericalReply
end TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded.ArithmeticSeed
