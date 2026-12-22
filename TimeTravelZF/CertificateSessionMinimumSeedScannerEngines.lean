import TimeTravelZF.CertificateSessionMinimumSeedScannerSafe

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Uniform.Fields.SeedScanner
open Program Stopping PRLogic PRA Scan Assembly Coding Parameter
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open Inaccessible.Induction Inaccessible.Induction.Provenance
open Pattern (Slots Matches eval up)
open Template.Standard (Admissible)
open ClaimCode.Path.ArithmeticRead (direct directValid)
open SeedInput
variable {n m r : Nat} {Δ : List (Formula n)}
set_option maxRecDepth 9000
set_option maxHeartbeats 1000000

open Transfer


open TreeScan.Travel.Inputs.Test (termEq)
open TreeScan.Travel.Inputs
open TreeScan.Travel.Agreement
open Inaccessible.Deduction.Permanent.Merge.Reserve.History (numberSubst)
/-- A scanner test generator paired with its response generator.
Both take the arity, the formula code and the specialization index. -/
structure Engines where
  trigger : Program 3
  reply : Program 3

namespace Engines
variable (E : Engines)

def item (E : Engines) (w a i : Term n) := RootCode.guardThree (.ternary E.trigger w a i)

def layer : Term 4 := PathCode.either 3 (E.item (.var 2) (.var 3) (.var 0)) (.var 1)

def base (q : Program 3) := Test.term (.numeral (n := 2) (program q))

def build (q : Program 3) := Program.recNat (base q) (Test.term E.layer)

def value (q : Program 3) (i w a : Term n) := Term.ternary (E.build q) i w a

def menu (k : Nat) := E.value (Specialize.extra k) (.var (n := 2) 0) (.var 0) (.var 1)

def zeroEq (q : Program 3) (w a : Term n) :
    Proof Δ (.eq (E.value q .zero w a) (.numeral (program q))) := by
  have e := termEq (Δ := Δ) (Scan.slots w a) (.numeral (program q))
  rw [numberSubst] at e
  exact Proof.eqTrans (.equation (.recZero (base q) _ (Scan.slots w a))) e

def nextEq (q : Program 3) (i w a : Term n) :
    Proof Δ (.eq (E.value q (.unary .succ i) w a)
      (PathCode.either 3 (E.item w a i) (E.value q i w a))) := by
  let σ := RootCut.four i (E.value q i w a) w a
  have e := termEq (Δ := Δ) σ E.layer
  simp only [layer,item,RootCode.guardThree,RootCode.guardTerm,PathCode.either,PathCode.guard,
    PathCode.branch,PathCode.binary,GateCode.threeArgs,GateCode.app,cons,Term.subst_binary,
    Term.subst_ternary,numberSubst,Term.subst] at e
  exact Proof.eqTrans (.equation (.recSucc (base q) _ (Scan.slots w a) i)) e

def valid (q : Program 3) (i w a : Term n) :
    Proof Δ (symbolOk (.numeral 3) (E.value q i w a)) := by
  let A := symbolOk (.numeral 3) (E.value q (.var 0) (rise w) (rise a))
  have h : Proof Δ (.all A) := by
    refine .induction A (.eq _ _) ?_ ?_
    · simp only [A,symbolOk,value,Formula.instantiate,Formula.subst,
        Term.subst_binary,Term.subst_ternary,Term.subst_one,numberSubst,dropRise,Term.subst,Fin.cases_zero]
      exact SeedSymbols.move (E.zeroEq q w a) (fixedSymbol q)
    · simp only [A,symbolOk,value,atSuccessor,Formula.subst,
        Term.subst_binary,Term.subst_ternary,Term.subst_one,numberSubst,stepRise,Term.subst,Fin.cases_zero]
      exact .impIntro (SeedSymbols.move (E.nextEq q (.var 0) (rise w) (rise a))
        (SeedSymbols.either (RootCode.guardThreeOk _) (.logical (.premise .zero))))
  simpa only [A,symbolOk,value,Formula.instantiate,Formula.subst,
    Term.subst_binary,Term.subst_ternary,Term.subst_one,numberSubst,dropRise,Term.subst,Fin.cases_zero]
    using Proof.allElim i h

def guardedScan (k : Nat) (u : Term 2) :=
  let arm := ScannerCode.closed bad (address u)
  ScannerCode.shared (ScannerCode.scanner (PathCode.either 3 arm (E.menu k))) (address u)

def scannerOk (k : Nat) (u : Term 2) {Γ : List (Formula 2)} :
    Proof Γ (symbolOk (.numeral 3) (E.guardedScan k u)) :=
  SeedSymbols.shared (SeedSymbols.scanner (SeedSymbols.either
    (SeedSymbols.closed (checkedBinary _) (checkedBinary _)) (E.valid (Specialize.extra k) _ _ _)))
      (checkedBinary _)

def scanPass (k : Nat) (u : Term 2) {Γ : List (Formula 2)} :
    Proof Γ (.eq (RootCode.guardThree (E.guardedScan k u)) (E.guardedScan k u)) :=
  RootCode.yes _ _ (E.scannerOk k u)

/-- The original test generator gives the original scanner exactly. -/
theorem inline (reply : Program 3) (k : Nat) (u : Term 2) :
    (Engines.mk Safe.encoded reply).guardedScan k u = Safe.guardedScan k u := rfl
end Engines

end TimeTravelZF.Arithmetic.Certificate.Uniform.Fields.SeedScanner
