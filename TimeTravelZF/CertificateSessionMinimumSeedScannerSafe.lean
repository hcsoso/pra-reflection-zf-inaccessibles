import TimeTravelZF.CertificateSessionMinimumSeedScannerGuard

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
namespace Safe

def encoded : Program 3 := Test.term (MenuGate.rule (.var 0) (.var 1) (.var 2))

def item (w a i : Term n) := RootCode.guardThree (.ternary encoded w a i)

def layer : Term 4 := PathCode.either 3 (item (.var 2) (.var 3) (.var 0)) (.var 1)

def base (q : Program 3) := Test.term (.numeral (n := 2) (program q))

def build (q : Program 3) := Program.recNat (base q) (Test.term layer)

def value (q : Program 3) (i w a : Term n) := Term.ternary (build q) i w a

def menu (k : Nat) := value (Specialize.extra k) (.var (n := 2) 0) (.var 0) (.var 1)

def zeroEq (q : Program 3) (w a : Term n) :
    Proof Δ (.eq (value q .zero w a) (.numeral (program q))) := by
  have e := termEq (Δ := Δ) (Scan.slots w a) (.numeral (program q))
  rw [numberSubst] at e
  exact Proof.eqTrans (.equation (.recZero (base q) _ (Scan.slots w a))) e

def nextEq (q : Program 3) (i w a : Term n) :
    Proof Δ (.eq (value q (.unary .succ i) w a)
      (PathCode.either 3 (item w a i) (value q i w a))) := by
  let σ := RootCut.four i (value q i w a) w a
  have e := termEq (Δ := Δ) σ layer
  simp only [layer,item,RootCode.guardThree,RootCode.guardTerm,PathCode.either,PathCode.guard,
    PathCode.branch,PathCode.binary,GateCode.threeArgs,GateCode.app,cons,Term.subst_binary,
    Term.subst_ternary,numberSubst,Term.subst] at e
  exact Proof.eqTrans (.equation (.recSucc (base q) _ (Scan.slots w a) i)) e

def valid (q : Program 3) (i w a : Term n) :
    Proof Δ (symbolOk (.numeral 3) (value q i w a)) := by
  let A := symbolOk (.numeral 3) (value q (.var 0) (rise w) (rise a))
  have h : Proof Δ (.all A) := by
    refine .induction A (.eq _ _) ?_ ?_
    · simp only [A,symbolOk,value,Formula.instantiate,Formula.subst,
        Term.subst_binary,Term.subst_ternary,Term.subst_one,numberSubst,dropRise,Term.subst,Fin.cases_zero]
      exact SeedSymbols.move (zeroEq q w a) (fixedSymbol q)
    · simp only [A,symbolOk,value,atSuccessor,Formula.subst,
        Term.subst_binary,Term.subst_ternary,Term.subst_one,numberSubst,stepRise,Term.subst,Fin.cases_zero]
      exact .impIntro (SeedSymbols.move (nextEq q (.var 0) (rise w) (rise a))
        (SeedSymbols.either (RootCode.guardThreeOk _) (.logical (.premise .zero))))
  simpa only [A,symbolOk,value,Formula.instantiate,Formula.subst,
    Term.subst_binary,Term.subst_ternary,Term.subst_one,numberSubst,dropRise,Term.subst,Fin.cases_zero]
    using Proof.allElim i h

theorem diagonal (p : Program 3) (m a i t : Nat) :
    eval (MenuCode.data i t m a) (.ternary p (.var 2) (.var 3) (.var 0)) =
      p.eval (three m a i) := rfl

theorem baseEq (p : Program 2) (f : Program 4) (m a : Nat) :
    (p.recNat f).eval (three 0 m a) = p.eval (Stopping.two m a) := rfl

theorem layerEq {A : Signed.Formula} (ok : A.arity ≤ m) (i : Nat) (p : Program 3) :
    (Test.term layer).eval (MenuCode.data i (program p) m A.code) =
      program (TreeScan.eitherP (Specialize.rule A m i) p) := by
  let ρ := MenuCode.data i (program p) m A.code
  have h : eval ρ (.ternary encoded (.var 2) (.var 3) (.var 0)) =
      program (Specialize.rule A m i) := by
    refine (diagonal encoded m A.code i (program p)).trans ?_
    change eval (three m A.code i) (MenuGate.rule (.var 0) (.var 1) (.var 2)) = _
    exact MenuGate.ruleEq ok rfl rfl rfl
  exact PathCode.eitherEq (RootCode.guardThreeEval ρ h)
    (show eval ρ (.var 1) = program p from rfl)

theorem buildEq {A : Signed.Formula} (ok : A.arity ≤ m) (q : Program 3) (i : Nat) :
    (build q).eval (three i m A.code) = program (Specialize.menu A m q i) := by
  unfold build
  induction i with
  | zero => exact (baseEq (base q) (Test.term layer) m A.code).trans (Pattern.numeralEval (Stopping.two m A.code) (program q))
  | succ i ih => rw [MenuCode.step,ih,layerEq ok,Specialize.menu]

theorem menuEq (k : Nat) {A : Signed.Formula} (ok : A.arity ≤ m) :
    eval (Stopping.two m A.code) (menu k) = program (Specialize.menu A m (Specialize.extra k) m) :=
  (MenuCode.diagonal (build (Specialize.extra k)) m A.code).trans (buildEq ok _ _)
def guardedScan (k : Nat) (u : Term 2) :=
  let arm := ScannerCode.closed bad (address u)
  ScannerCode.shared (ScannerCode.scanner (PathCode.either 3 arm (menu k))) (address u)

def scannerOk (k : Nat) (u : Term 2) {Γ : List (Formula 2)} :
    Proof Γ (symbolOk (.numeral 3) (guardedScan k u)) :=
  SeedSymbols.shared (SeedSymbols.scanner (SeedSymbols.either
    (SeedSymbols.closed (checkedBinary _) (checkedBinary _)) (valid (Specialize.extra k) _ _ _)))
      (checkedBinary _)

theorem scannerEval (k : Nat) (u : Term 2) (h : Reads u) (A : Signed.Formula) (ok : A.arity ≤ m) :
    eval (Stopping.two m A.code) (guardedScan k u) = program (Volume.controller k A ok) := by
  have addr := binaryEval _ (OpenCode.addressEq ok (h m A ok))
  have hb : eval (Stopping.two m A.code) bad = program (Source.Quote.form (Matrix.bad A m)) :=
    binaryEval _ ((Layout.generic _ _ _).trans (BookCode.badEq m A))
  exact ScannerCode.sharedEq (Matrix.book A ok)
    (ScannerCode.scannerEq (PathCode.eitherEq (ScannerCode.closedEq (Matrix.book A ok) hb addr)
      (menuEq k ok))) addr

def scanPass (k : Nat) (u : Term 2) {Γ : List (Formula 2)} :
    Proof Γ (.eq (RootCode.guardThree (guardedScan k u)) (guardedScan k u)) :=
  RootCode.yes _ _ (scannerOk k u)

theorem agreement (z : Fields) (k : Nat) (u : Term 2) (h : Reads u)
    (hz : z.symbol = guardedRoot k u) (A : Signed.Formula) (ok : A.arity ≤ m) :
    Pattern.Matches (Stopping.two m A.code) (z.physicalSlots k) (real k (.zero 3) A ok) ∧
    eval (Stopping.two m A.code) (guardedScan k u) = program (Volume.controller k A ok) :=
  ⟨realMatch (show Genuine z k A ok from by unfold Genuine; rw [hz]; exact guardedRootEval k u h m A ok),
    scannerEval k u h A ok⟩

end Safe
end TimeTravelZF.Arithmetic.Certificate.Uniform.Fields.SeedScanner
