import TimeTravelZF.CertificateEmbeddedQuote

set_option autoImplicit false
set_option maxHeartbeats 26000
namespace TimeTravelZF.Arithmetic.Certificate.GroupCode
open Program Stopping Coding PRLogic PRA Scan Scan.MP Assembly
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open Inaccessible.Induction
open Indexed (W X fetch scan atKey evalScan)
open Target (choice choose previous previousL previousR cEq wrapEq pairEq)
variable {n : Nat} {Δ : List (Formula n)} {w x y : Term n}

open Inaccessible.Induction.Transfer TreeScan
open TreeScan.Library.Encode (val)
open TreeScan.Travel.Inputs TreeScan.Travel.Agreement
open Pattern (eval consEval)
open RootCut (four)
open DenialCode (tagged taggedEq paired pairedEq tagCode pairCodeOf tagEq joinEq)
open Script.Counter (matrixCode block bindRev omegaCode)
open TupleCode (loop advance enter first rest firstEval restEval params save run runEval
  binaryEval call callEq predEval fourEval)
open EmbeddedCode (sameP sameValue matrixValue leastValue)
variable {m : Nat}

def value (x : Term n) :=
  appCode (.numeral 2) x
    (cons (.numeral Base.Equations.literal) (cons (.numeral Base.Equations.literal) .zero))

theorem valueEq {ρ : Fin n → Nat} {p : Program 2} (h : eval ρ x = program p) :
    eval ρ (value x) = term (val (n := m) p) := by
  simp only [value,appCode,consEval,Pattern.numeralEval,h]
  rfl

def sameSlot (x : Term n) := value (.unary sameP (.binary .pairCode (.unary .succ x) .zero))
def param (x : Term n) := cons .zero (.unary .succ x)
def pattern (i s : Term n) := tagTerm 10 (joinCode 9 (joinCode 5 (Literal.numeral i) .zero) s)
def argument (x : Term n) :=
  Pattern.expr (four (param x) (sameSlot x) (param x) (sameSlot x))
    (pattern (.var 0) (.var 1))

theorem sameSlotEq (ρ : Fin n → Nat) (x : Term n) :
    eval ρ (sameSlot x) =
      term (val (n := m) (Source.Quote.form (Aux.sameAt (eval ρ x+1) 0))) := by
  have hx : eval ρ (.binary .pairCode (.unary .succ x) .zero) = Coding.pair (eval ρ x+1) 0 := by
    rw [binaryEval,eval_pairCode]
    rfl
  have h (u : Term n) (p : Program 1) :
      eval ρ (.unary p u) = call p (eval ρ u) := rfl
  refine valueEq ?_
  rw [h,hx]
  exact sameValue _ _

end TimeTravelZF.Arithmetic.Certificate.GroupCode