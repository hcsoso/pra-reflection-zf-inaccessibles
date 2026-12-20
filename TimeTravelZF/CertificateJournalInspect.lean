import TimeTravelZF.CertificateMenuBook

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

def check (x : Term n) :=
  guard 2 (fixedP (TreeScan.contextOf.apply₁ (.proj (n := 2) 0)))
    (fixedP (.proj (n := 2) 1)) (unary (scan x) (fixedP (.proj (n := 2) 0)))

theorem checkEq (h : eval ρ x = program s) :
    eval ρ (check x) = program (TreeScan.checkAt s) :=
  guardEq (fixedEq _) (fixedEq _) (unaryEq (scanEq h) (fixedEq _))

def expr (a : Term m) : Term n := fixedP (Test.term a)
theorem exprEq (a : Term m) : eval ρ (expr a) = program (Test.term a) := fixedEq _

theorem oneEq {a : Term m} {f : Program 1} (hf : eval ρ y = program f)
    (ha : eval ρ x = program (Test.term a)) :
    eval ρ (unary y x) = program (Test.term (.unary f a)) :=
  unaryEq hf ha

theorem twoEq {a b : Term m} {f : Program 2} (hf : eval ρ z = program f)
    (ha : eval ρ x = program (Test.term a)) (hb : eval ρ y = program (Test.term b)) :
    eval ρ (binary z x y) = program (Test.term (.binary f a b)) :=
  binaryEq hf ha hb

def proves (x : Term n) (l g : Term m) :=
  equal m (binary (check x) (expr l) (expr g)) (expr (Term.one : Term m))

theorem provesEq (h : eval ρ x = program s) (l g : Term m) :
    eval ρ (proves x l g) = program (Test.code (TreeScan.provesAt s l g)) :=
  equalEq (twoEq (checkEq h) (exprEq l) (exprEq g)) (exprEq _)

def lowerTest (m : Nat) (x y : Term n) :=
  equal m (binary (fixedP .add) y (binary (fixedP .sub) x y)) x

theorem lowerEq {a b : Term m} (ha : eval ρ x = program (Test.term a))
    (hb : eval ρ y = program (Test.term b)) :
    eval ρ (lowerTest m x y) = program (Test.code (lower a b)) :=
  equalEq (twoEq (fixedEq .add) hb (twoEq (fixedEq .sub) ha hb)) ha

def cover (y : Term n) (p l : Term m) :=
  lowerTest m (unary y (expr p)) (expr (demand l))

theorem coverEq (h : eval ρ y = program (M.fuel k)) (p l : Term m) :
    eval ρ (cover y p l) = program (Test.code (covered M k p l)) :=
  lowerEq (oneEq h (exprEq p)) (exprEq (demand l))

def tests (x y : Term n) (p j f l w g : Term m) :=
  both m (proves x l (TreeScan.push f g))
    (both m (fixedP (Test.code (TreeScan.Travel.Agreement.WidthScan.valid l
      (TreeScan.Travel.size (TreeScan.Env.obj w)))))
      (both m (cover y p l) (fixedP (Test.code (TreeScan.Env.live j (TreeScan.Env.obj w))))))

theorem testsEq (hs : eval ρ x = program s) (hf : eval ρ y = program (M.fuel k))
    (p j f l w g : Term m) :
    eval ρ (tests x y p j f l w g) = program (Test.code (facts M k s p j f l w g)) :=
  bothEq (provesEq hs _ _) (bothEq (fixedEq _) (bothEq (coverEq hf _ _) (fixedEq _)))

def implication (x y : Term n) (p j f l w g : Term m) :=
  GateCode.select m (fixedP (Test.code (Script.Scan.nonzeroTerm l)))
    (tests x y p j f l w g) (fixedP (constNat m 1))

theorem implicationEq (hs : eval ρ x = program s) (hf : eval ρ y = program (M.fuel k))
    (p j f l w g : Term m) :
    eval ρ (implication x y p j f l w g) = program (Test.code (rule M k s p j f l w g)) :=
  GateCode.selectEq (fixedEq _) (testsEq hs hf _ _ _ _ _ _) (fixedEq _)

def compose {d r : Nat} (x : Term n) (v : Arguments d r) :=
  GateCode.app r x (.numeral (Certificate.args v))

theorem composeEq {d r : Nat} {q : Program r} (h : eval ρ x = program q) (v : Arguments d r) :
    eval ρ (compose x v) = program (q.comp v) := by
  simp only [compose,GateCode.app,Pattern.consEval,numeralEval,h,program]

def inspectP (x y : Term n) :=
  compose (implication x y (.var (n := 6) 0) (.var 1) (.var 2) (.var 3) (.var 4) (.var 5)) fields

theorem inspectEq (hs : eval ρ x = program s) (hf : eval ρ y = program (M.fuel k)) :
    eval ρ (inspectP x y) = program (inspectLog M k s) :=
  composeEq (implicationEq hs hf _ _ _ _ _ _) fields

end TimeTravelZF.Arithmetic.Certificate.JournalCode
