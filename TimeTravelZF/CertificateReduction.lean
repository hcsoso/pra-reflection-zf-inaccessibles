import TimeTravelZF.CertificateRestore
import TimeTravelZF.CertificateGoal

/-! Compilation of a symbolic refutation into the required binary program. -/
set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Uniform
open Program PRLogic PRA Scan Assembly
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open Inaccessible Inaccessible.Induction

def width : Term 2 := .unary .succ (.var 0)
def context (k : Nat) : Term 2 := cons (.binary (input k) (.var 0) (.var 1)) .zero
def conclusion : Term 2 := .binary Target.formP (.var 1) .zero
def hypotheses : List (Formula 2) := [admissible (.var 0) (.var 1)]

def compile (p : Term 2) := TreeScan.Travel.Inputs.Test.term p

def compileEq {Δ : List (Formula 2)} (p : Term 2) :
    Proof Δ (.eq (.binary (compile p) (.var 0) (.var 1)) p) := by
  let xs : Fin 2 → Term 2 := Fin.cases (.var 0) (Fin.cases (.var 1) Fin.elim0)
  have h := TreeScan.Travel.Inputs.Test.termEq (Δ := Δ) xs p
  have e : xs = Term.var := by
    funext i
    exact Fin.cases rfl (Fin.cases rfl (fun j => Fin.elim0 j)) i
  have y : p.subst xs = p := by rw [e, Term.subst_var]
  rw [y] at h
  exact h

def body (k : Nat) (p : Term 2) :=
  compile (restoreCode width (context k) conclusion p)

def refutation (k : Nat) (p : Term 2) :=
  Proof hypotheses ((rules (language k)).ok p width (cons (Assembly.neg conclusion) (context k)) bottom)

def fromRefutation (k : Nat) (p : Term 2)
    (env : Proof hypotheses (envOk width (context k)))
    (ok : Proof hypotheses (well width conclusion))
    (bad : refutation k p) : requirement k (body k p) := by
  have h := restore (language k) env ok bad
  exact (mapOne (course (step (withIntro (engine k)))) (compileEq _)).eqTrans h

end TimeTravelZF.Arithmetic.Certificate.Uniform