import TimeTravelZF.CertificateScannerCode

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.ScannerCode
open PathCode
open Program Stopping Coding PRLogic
open Aux Aux.Replay Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open Lowering
open Inaccessible.Induction.Transfer
open TreeScan.Library (paths follow stepP)

open Pattern (eval consEval numeralEval)
open Scan (cons)

open GateCode (app threeArgs threeArgsEq)
variable {n m : Nat} {ρ : Fin n → Nat} {x y z : Term n} {a b c : Program m}

def includeBooks (x : Term n) : List Book → Term n
  | [] => x
  | b :: bs => either 3 (fixedP (TreeScan.ClosedUse.rule b.closed)) (includeBooks x bs)

theorem includeEq {p : Program 3} (h : Pattern.eval ρ x = program p) (bs : List Book) :
    Pattern.eval ρ (includeBooks x bs) = program (Inaccessible.Induction.Transfer.extend p bs) := by
  induction bs with
  | nil => exact h
  | cons b bs ih =>
    rw [includeBooks,Inaccessible.Induction.Transfer.extend]
    exact eitherEq (fixedEq _) ih

def basics (x : Term n) :=
  either 3 (fixedP TreeScan.witnessRule)
    (either 3 (fixedP TreeScan.unpackRule) (either 3 (fixedP (TreeScan.Keep.rule 2)) x))

def literals (x : Term n) :=
  either 3 (fixedP (Literal.rule Literal.successorBody))
    (either 3 (fixedP TreeScan.Inst.rule) (either 3 (fixedP TreeScan.splitRule)
      (either 3 (fixedP TreeScan.cutRule) (either 3 (fixedP TreeScan.clashRule) x))))

theorem basicEq {p : Program 3} (h : Pattern.eval ρ x = program p) :
    Pattern.eval ρ (basics x) = program (Reader.basic p) :=
  eitherEq (fixedEq _) (eitherEq (fixedEq _) (eitherEq (fixedEq _) h))

theorem literalsEq {p : Program 3} (h : Pattern.eval ρ x = program p) :
    Pattern.eval ρ (literals x) = program (Literal.steps p) :=
  eitherEq (fixedEq _) (eitherEq (fixedEq _) (eitherEq (fixedEq _)
    (eitherEq (fixedEq _) (eitherEq (fixedEq _) h))))

def scanner (x : Term n) := includeBooks (literals (basics x)) transferBooks
theorem scannerEq {p : Program 3} (h : Pattern.eval ρ x = program p) :
    Pattern.eval ρ (scanner x) = program (Reader.scanner p) :=
  includeEq (literalsEq (basicEq h)) _

def controller (u menu : Term 2) :=
  let y := OpenCode.assemble u
  let bad : Term 2 := .binary BookCode.bad (.var 0) (.var 1)
  shared (scanner (either 3 (closed bad y) menu)) y

theorem controllerEq {A : Signed.Formula} {u menu : Term 2}
    (k : Nat) (ok : A.arity ≤ m) (h : OpenCode.Reads A ok u)
    (e : Pattern.eval (two m A.code) menu = program (Specialize.menu A m (Specialize.extra k) m)) :
    Pattern.eval (two m A.code) (controller u menu) = program (Volume.controller k A ok) := by
  have addr := OpenCode.addressEq ok h
  have bad : Pattern.eval (two m A.code) (.binary BookCode.bad (.var 0) (.var 1)) =
      program (Source.Quote.form (Matrix.bad A m)) := (Layout.generic _ _ _).trans (BookCode.badEq m A)
  exact sharedEq (Matrix.book A ok)
    (scannerEq (eitherEq (closedEq (Matrix.book A ok) bad addr) e)) addr

end TimeTravelZF.Arithmetic.Certificate.ScannerCode