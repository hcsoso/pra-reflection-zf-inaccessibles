import TimeTravelZF.CertificateTupleBack

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.TupleCode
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

variable {m : Nat}
def front (k : Nat) (a z : Term n) := push (rendered a) (push z (Denial.context k))
def source (k : Nat) (A : Signed.Formula) (m : Nat) :=
  let xs := Reflection.variables m
  push (rendered (Tuple.target A xs)) (Specialize.context k A xs)

def entry (k : Nat) :=
  Pattern.expr (four RootCut.target DenialCode.code RootCut.target DenialCode.code)
    (front k (.var 0) (.var 1))
theorem entryEval (k : Nat) (A : Signed.Formula) (ok : A.arity ≤ m) :
    eval (two m A.code) (entry k) = term (source k A m) := by
  let xs := Reflection.variables m
  let a := Tuple.target A xs
  let z := Specialize.denial A xs
  refine (Pattern.exprEval _ _ (four a z a z) ?_ (front k (.var 0) (.var 1))).trans ?_
  · intro i
    have ha := RootCut.targetEval m A
    have hz := DenialCode.exactCode m A ok
    exact Fin.cases ha (Fin.cases hz (Fin.cases ha (Fin.cases hz (fun j => Fin.elim0 j)))) i
  · simp only [front,push,rendered,Term.subst_unary,Term.subst_binary,RootCut.contextSub,Term.subst]
    rfl

def omega : Term 2 := .numeral (MatrixCode.S (ZF.Omega.leastInductive 0).code)
def args : Term 2 := .binary tail (.var 0) (.var 1)
def opening (k : Nat) := four omega args (entry k) (entry k)
def initial (k : Nat) := Pattern.expr (opening k)
  (Tuple.context (rendered (.var 0)) (rendered (.var 1)) (.var 2))
def close (k : Nat) (t : Term 2) := Pattern.expr (four omega args (entry k) t)
  (Tuple.openCell (rendered (.var 0)) (rendered (.var 1)) (.var 2) (.var 3))

theorem fourEval {ρ : Fin 2 → Nat} {a b c d : Term 2} {A B C D : Term n}
    (ha : eval ρ a = term A) (hb : eval ρ b = term B) (hc : eval ρ c = term C)
    (hd : eval ρ d = term D) (i : Fin 4) :
    eval ρ (four a b c d i) = term (four A B C D i) :=
  Fin.cases ha (Fin.cases hb (Fin.cases hc (Fin.cases hd (fun j => Fin.elim0 j)))) i

theorem openingEval (k : Nat) (A : Signed.Formula) (ok : A.arity ≤ m)
    {t : Term 2} {r : Term (m+1)} (ht : eval (two m A.code) t = term r) (i : Fin 4) :
    eval (two m A.code) (four omega args (entry k) t i) =
      term (four omegaCode (Tuple.tail A (Reflection.variables m)) (source k A m) r i) := by
  have o : eval (two m A.code) omega = term (omegaCode (n := m+1)) :=
    (Pattern.numeralEval _ _).trans (MatrixCode.shapeEq (m+1) _)
  have a := (Layout.generic tail m A.code).trans (tailEq m A)
  exact fourEval o a (entryEval k A ok) ht i

theorem initialEval (k : Nat) (A : Signed.Formula) (ok : A.arity ≤ m) :
    eval (two m A.code) (initial k) =
      term (Tuple.initial A (Reflection.variables m) (source k A m)) := by
  unfold initial opening
  rw [Pattern.exprEval _ _ _ (openingEval k A ok (entryEval k A ok))]
  simp only [Tuple.context,push,joinCode,tagTerm,rendered,imageOf,Term.subst_binary,
    Term.subst_unary,Pattern.substNum,Term.subst]
  rfl

theorem closeEval (k : Nat) (A : Signed.Formula) (ok : A.arity ≤ m)
    {t : Term 2} {r : Term (m+1)} (ht : eval (two m A.code) t = term r) :
    eval (two m A.code) (close k t) =
      term (Tuple.openCell (rendered omegaCode) (rendered (Tuple.tail A (Reflection.variables m)))
        (source k A m) r) := by
  unfold close
  rw [Pattern.exprEval _ _ _ (openingEval k A ok ht),openSub]
  simp only [rendered,Term.subst_unary,Term.subst]
  rfl

end TimeTravelZF.Arithmetic.Certificate.TupleCode