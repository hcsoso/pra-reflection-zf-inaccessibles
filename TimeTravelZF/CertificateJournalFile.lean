import TimeTravelZF.CertificateJournalInspect

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.JournalCode
open Program Stopping Coding PRLogic
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open Inaccessible.Induction.Transfer.Funded (Model)
open TreeScan.Travel.Inputs
open TimeTravelZF.ReflectionEngine.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh (covered)
open TimeTravelZF.ReflectionEngine.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog (facts rule holds)
open TimeTravelZF.ReflectionEngine.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog renaming inspect → inspectLog
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog (fields)
open Pattern (eval numeralEval)
open PathCode (unary binary unaryEq binaryEq guard guardEq)
open ScannerCode (fixedP fixedEq scan scanEq)
open MenuGate (equal equalEq both bothEq)
open TreeScan.Travel.Funding (demand)
variable {n m : Nat} {ρ : Fin n → Nat} {x y z : Term n}
variable {M : Model} {k : Nat} {s : Program 3}


open TreeScan.Travel (size pair)
open Assembly
open Pattern (form consEval)
open TimeTravelZF.ReflectionEngine.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded.Journal (filed)
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Service.Least.Drawing (stored)
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Scan renaming holds → vaultHolds
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Replay.SetReply.Ticket.Credit (funded)

def entry (x : Term n) :=
  binary x (fixedP (getDefault.apply₂ (Program.leftCode.apply₁ (.proj (n := 2) 1)) (.proj 0)))
    (fixedP (Program.rightCode.apply₁ (.proj (n := 2) 1)))

def advance (x : Term n) :=
  GateCode.select 3 (binary x (fixedP (.proj (n := 3) 0)) (fixedP (.proj (n := 3) 2)))
    (fixedP (.proj (n := 3) 1)) (fixedP (Program.succ.apply₁ (.proj (n := 3) 0)))

def verify (x : Term n) := ScannerCode.recurse (fixedP (.zero 1)) (advance (entry x))

theorem entryEq {p : Program 2} (h : eval ρ x = program p) :
    eval ρ (entry x) = program (Archive.Entries.step p) :=
  binaryEq h (fixedEq _) (fixedEq _)

theorem advanceEq {p : Program 2} (h : eval ρ x = program p) :
    eval ρ (advance x) = program (TreeScan.Travel.Inputs.step p) :=
  GateCode.selectEq (binaryEq h (fixedEq _) (fixedEq _)) (fixedEq _) (fixedEq _)

theorem verifyEq {p : Program 2} (h : eval ρ x = program p) :
    eval ρ (verify x) = program (TreeScan.Travel.Inputs.check (Archive.Entries.step p)) :=
  ScannerCode.recurseEq (fixedEq _) (advanceEq (entryEq h))

def compare (σ : Pattern.Slots n m) (x : Term n) (l t : Term m) :=
  equals (appCode (.numeral 2) x (Pattern.args (fun i : Fin 2 =>
    Pattern.expr (σ 0) (Fin.cases l (Fin.cases t Fin.elim0) i))))
    (Pattern.expr (σ 0) .zero)

theorem compareEq {p : Program 2} (h : eval ρ x = program p)
    (σ : Pattern.Slots n m) (l t : Term m) :
    eval ρ (compare σ x l t) = eval ρ (form σ (.eq (.binary p l t) .zero)) := by
  rw [compare,Pattern.form,Term.binary,Pattern.expr]
  simp only [equals,appCode,consEval,numeralEval,h]

def record (σ : Pattern.Slots n m) (x y : Term n) (a log : Term m) :=
  compare σ (verify (inspectP x y)) (size log) (pair log a)

theorem recordEq (hs : eval ρ x = program s) (hf : eval ρ y = program (M.fuel k))
    (σ : Pattern.Slots n m) (a log : Term m) :
    eval ρ (record σ x y a log) = eval ρ (form σ (holds M k s a log)) :=
  compareEq (verifyEq (inspectEq hs hf)) σ _ _

def file (σ : Pattern.Slots n m) (k : Nat) (x y : Term n)
    (a N table p labels tape log shelf : Term m) :=
  Assembly.conj (form σ (stored k N table p labels log shelf))
    (Assembly.conj (record σ x y a log)
      (form σ (.conj (vaultHolds k labels tape p log shelf) (funded log))))

theorem sandwich {σ : Pattern.Slots n m} {B : Formula m} (A C : Formula m)
    (h : eval ρ x = eval ρ (form σ B)) :
    eval ρ (Assembly.conj (form σ A) (Assembly.conj x (form σ C))) =
      eval ρ (form σ (.conj A (.conj B C))) := by
  simp only [Pattern.form]
  simp only [Assembly.conj,consEval,h]

theorem fileEq (hs : eval ρ x = program s) (hf : eval ρ y = program (M.fuel k))
    (σ : Pattern.Slots n m) (a N table p labels tape log shelf : Term m) :
    eval ρ (file σ k x y a N table p labels tape log shelf) =
      eval ρ (form σ (filed M k s a N table p labels tape log shelf)) :=
  sandwich _ _ (recordEq hs hf σ a log)

def journal (σ : Pattern.Slots n 29) (k : Nat) (x y : Term n) :=
  file σ k x y (.var 20) (.var 21) (.var 27) (.var 0) (.var 17) (.var 18) (.var 10) (.var 19)

theorem journalEq (hs : eval ρ x = program s) (hf : eval ρ y = program (M.fuel k))
    (σ : Pattern.Slots n 29) :
    eval ρ (journal σ k x y) = eval ρ (form σ (FamilyCode.journal k M s)) :=
  fileEq hs hf σ (.var 20) (.var 21) (.var 27) (.var 0) (.var 17) (.var 18) (.var 10) (.var 19)

end TimeTravelZF.Arithmetic.Certificate.JournalCode
