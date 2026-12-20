import TimeTravelZF.CertificateTupleFront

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
def start (k : Nat) : Term 2 :=
  cons (.var 0) (cons MatrixCode.bodyTerm (cons (initial k) .zero))
def saved (k : Nat) := Term.binary (run down) (.var 0) (start k)
def resume (k : Nat) (t : Term 2) :=
  first (.binary (run back) (.var 0) (cons t (stack (saved k))))
def script (k : Nat) (t : Term 2) := close k (resume k t)

theorem runEval (ρ : Fin 2 → Nat) (f : Program 1) (x y : Term 2) :
    eval ρ (.binary (run f) x y) = loop f (eval ρ x) (eval ρ y) := binaryEval _ _ _ _
theorem zeroEval (ρ : Fin 2 → Nat) : eval ρ .zero = 0 := rfl
theorem packParams (j a g s : Nat) :
    node j (node a (node g s)) = params j a g s := rfl
theorem savedEval (k : Nat) (A : Signed.Formula) (ok : A.arity ≤ m) :
    let xs := Reflection.variables m
    let g := source k A m
    eval (two m A.code) (saved k) =
      params 0 (term (Tuple.body A xs)) (term (Tuple.result A xs g))
        (history (Tuple.body A xs) xs.reverse (Tuple.initial A xs g) 0) := by
  let xs := Reflection.variables m
  have e := downEq (Tuple.body A xs) xs.reverse (Tuple.initial A xs (source k A m)) 0 (canonical m)
  have h : xs.reverse.length = m := by simp [xs,Reflection.variables]
  rw [h] at e
  have j : eval (two m A.code) (.var 0) = m := rfl
  simp only [saved,start,runEval,consEval,MatrixCode.bodyEval,initialEval k A ok,j,zeroEval,packParams]
  unfold Tuple.result
  exact e

theorem contextEval (k : Nat) (A : Signed.Formula) (ok : A.arity ≤ m) :
    eval (two m A.code) (ctx (saved k)) =
      term (Tuple.result A (Reflection.variables m) (source k A m)) := by
  simp only [ctx,firstEval,restEval,savedEval k A ok,params,fstNode,sndNode]

theorem resumeEval (k : Nat) (A : Signed.Formula) (ok : A.arity ≤ m)
    {t : Term 2} {r : Term (m+1)} (ht : eval (two m A.code) t = term r) :
    let xs := Reflection.variables m
    eval (two m A.code) (resume k t) =
      term (Tuple.peel (Tuple.body A xs) r xs.reverse (Tuple.initial A xs (source k A m))) := by
  let xs := Reflection.variables m
  have e := backEq (Tuple.body A xs) r xs.reverse (Tuple.initial A xs (source k A m)) 0
  have h : xs.reverse.length = m := by simp [xs,Reflection.variables]
  rw [h] at e
  have j : eval (two m A.code) (.var 0) = m := rfl
  simp only [resume,firstEval,runEval,consEval,ht,stack,restEval,savedEval k A ok,params,sndNode,j]
  exact (congrArg fstN e).trans (fstNode _ _)

theorem scriptEval (k : Nat) (A : Signed.Formula) (ok : A.arity ≤ m)
    {t : Term 2} {r : Term (m+1)} (ht : eval (two m A.code) t = term r) :
    eval (two m A.code) (script k t) =
      term (Tuple.script A (Reflection.variables m) (source k A m) r) :=
  closeEval k A ok (resumeEval k A ok ht)

def branch (k : Nat) (A : Signed.Formula) (ok : A.arity ≤ m) :=
  let xs := Reflection.variables m
  let z := Specialize.denial A xs
  let h := Tuple.result A xs (source k A m)
  Assemble.branch A xs z h
    (Specialize.finishTree A xs (Specialize.arity A ok) (push (Assemble.goal A xs z) h))

theorem rootEval (k : Nat) (A : Signed.Formula) (ok : A.arity ≤ m) {t : Term 2}
    (ht : eval (two m A.code) t = term (branch k A ok)) :
    eval (two m A.code) (RootCut.root k (script k t)) = program (Specialize.rootProgram k A ok) :=
  RootCut.rootEval k A ok (scriptEval k A ok ht)

end TimeTravelZF.Arithmetic.Certificate.TupleCode