import TimeTravelZF.CertificateBookRows

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.BookCode
open Program Stopping Coding PRLogic PRA Scan Scan.MP Assembly
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open Inaccessible.Induction
open Indexed (W X fetch scan atKey evalScan)
open Target (choice choose previous previousL previousR cEq wrapEq pairEq)
variable {n : Nat} {Δ : List (Formula n)} {w x y : Term n}

open Inaccessible.Induction.Transfer TreeScan
open TreeScan.Library.Encode (val)
open Source.Quote (form lit num mk)
open SourceProgram (P)
open Pattern (eval)
variable {m : Nat}
open SourceProgram (tagged taggedEq paired pairedEq tagCode pairCodeOf tagEq mkEq literal literalEq)
open Aux ZF.Bisimulation
open Script.Counter (matrixCode block bindRev omegaCode)

def enclose (j : Nat) := Program.recNat (.proj 0 : Program 1)
  ((tagged j (.proj 1)).apply₂ (.proj 0) (.proj 1))
theorem encloseNext (j b i : Nat) :
    (enclose j).eval (two (i+1) b) = tagCode j ((enclose j).eval (two i b)) := by
  rw [enclose,TupleCode.recNext,onTwo,taggedEq,project,last₂]
theorem objectsEq (j : Nat) (B : F) :
    (enclose 10).eval (two j (program (form B))) = program (form (Matrix.objects j B)) := by
  induction j with
  | zero => rfl
  | succ j ih => rw [encloseNext,ih,SourceProgram.tagEq]; rfl
theorem numbersEq (j : Nat) (B : F) :
    (enclose 11).eval (two j (program (form B))) = program (form (Matrix.numbers j B)) := by
  induction j with
  | zero => rfl
  | succ j ih => rw [encloseNext,ih,SourceProgram.tagEq]; rfl

def base := (enclose 10).apply₂ (succ.apply₁ (.proj 0)) body
def bad := (enclose 11).apply₂ (.proj 0) base
theorem baseEq (m : Nat) (A : Signed.Formula) :
    base.eval (two m A.code) = program (form (Specialize.base A m)) := by
  rw [base,app₂,Symbol.succEval,project,first₂,bodyEq,objectsEq]
  rfl
theorem badEq (m : Nat) (A : Signed.Formula) :
    bad.eval (two m A.code) = program (form (Matrix.bad A m)) := by
  rw [bad,app₂,project,first₂,baseEq,numbersEq]
  rfl

def book := GroupCode.value (.binary bad (.var (n := 2) 0) (.var 1))
theorem bookEq (m : Nat) (A : Signed.Formula) :
    eval (two m A.code) book = term (ClosedUse.form (n := m+1) (Matrix.bad A m)) :=
  GroupCode.valueEq ((Layout.generic _ _ _).trans (badEq m A))

end TimeTravelZF.Arithmetic.Certificate.BookCode