import TimeTravelZF.CertificateGroupSlot

set_option autoImplicit false
set_option maxHeartbeats 30000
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

theorem patternEq {ρ : Fin n → Nat} {i s : Term m} {p q : Term n}
    (hi : eval ρ p = term i) (hs : eval ρ q = term s) :
    eval ρ (Pattern.expr (four p q p q) (pattern (.var 0) (.var 1))) = term (pattern i s) := by
  refine (Pattern.exprEval _ _ (four i s i s) ?_ (pattern (.var 0) (.var 1))).trans ?_
  · intro l
    exact Fin.cases hi (Fin.cases hs (Fin.cases hi (Fin.cases hs (fun u => Fin.elim0 u)))) l
  · simp only [pattern,tagTerm,joinCode,Literal.numeral,Term.subst_unary,Term.subst_binary,
      Term.subst_zero,Term.subst,Pattern.substNum]
    rfl

theorem argEq {j : Nat} (hj : j < m) :
    eval (Fin.cases j Fin.elim0) (argument (.var (n := 1) 0)) =
      term (Assemble.arg (Reflection.variables m) j) := by
  let i := Term.var (n := m+1) (Fin.succ (⟨j,hj⟩ : Fin m))
  let s := val (n := m+1) (Source.Quote.form (Aux.sameAt (j+1) 0))
  have hi : eval (Fin.cases j Fin.elim0) (param (.var (n := 1) 0)) = term i := by
    rw [param,consEval]; rfl
  have hs := sameSlotEq (m := m+1) (Fin.cases j Fin.elim0) (.var (n := 1) 0)
  rw [show eval (Fin.cases j Fin.elim0) (.var (n := 1) 0) = j from rfl] at hs
  have lt : j < (Reflection.variables m).length := by simpa [Reflection.variables] using hj
  have e : Assemble.arg (Reflection.variables m) j = pattern i s := by
    rw [Assemble.arg,List.getElem?_eq_getElem lt,Option.getD_some]
    simp only [Reflection.variables,List.getElem_ofFn]
    rfl
  rw [e]
  exact patternEq hi hs

def argP := Test.term (argument (.var (n := 1) 0))
theorem argValue {j : Nat} (hj : j < m) :
    call argP j = term (Assemble.arg (Reflection.variables m) j) := (callEq (argument (.var 0)) j).trans (argEq hj)

def joinP := DenialCode.tagged 9 (DenialCode.paired (.proj 0) (.proj 1))
theorem joinValue (a b : Term n) :
    joinP.eval (two (term a) (term b)) = term (joinCode 9 a b) := by
  rw [joinP,taggedEq,pairedEq,Program.project,Program.project,first₂,last₂]
  exact joinEq _ _ _

def step (p : Program 1) (u : Program 2) := u.apply₂ (p.apply₁ (.proj 0 : Program 3)) (.proj 1)
def rows := Program.recNat (.proj 0 : Program 1) (step argP joinP)
theorem stepEq (p : Program 1) (u : Program 2) (j r b : Nat) :
    (step p u).eval (three j r b) = u.eval (two (call p j) r) := by
  rw [step,app₂,app₁,Program.project,Program.project,first₃,second₃]
  rfl
theorem next (b j : Nat) :
    rows.eval (two (j+1) b) = joinP.eval (two (call argP j) (rows.eval (two j b))) :=
  (TupleCode.recNext (step argP joinP) b j).trans (stepEq _ _ _ _ _)

theorem rowsEq (b : Term (m+1)) (j : Nat) (h : j ≤ m) :
    rows.eval (two j (term b)) = term (Assemble.all (Reflection.variables m) b j) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [next,argValue h,ih (Nat.le_of_succ_le h),joinValue,Assemble.all]

end TimeTravelZF.Arithmetic.Certificate.GroupCode