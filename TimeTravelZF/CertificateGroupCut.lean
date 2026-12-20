import TimeTravelZF.CertificateGroupBack

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.GroupCode
open Program Stopping Coding PRLogic PRA Scan Scan.MP Assembly
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open Inaccessible.Induction
open Indexed (W X fetch scan atKey evalScan)
open Target (choice choose previous previousL previousR cEq wrapEq pairEq)
variable {n : Nat} {Δ : List (Formula n)} {w x y : Term n}

open Inaccessible.Induction.Transfer
open TreeScan hiding enter ctx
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
open TupleCode (ctx stack zeroEval packParams)
open Lowering

def log (k : Nat) := ctx (TupleCode.saved k)
def start (k : Nat) := operation deny target (log k) target (log k)
def saved (k : Nat) :=
  Term.binary (TupleCode.run down) (.var 0) (cons (.var 0) (cons core (cons (start k) .zero)))
def endProof (k : Nat) := operation base least matrix DenialCode.code (ctx (saved k))
def tree (k : Nat) :=
  first (.binary (TupleCode.run back) (.var 0) (cons (endProof k) (stack (saved k))))
def cut (k : Nat) (t : Term 2) := operation cutCell target (log k) t (tree k)

def file (k : Nat) (A : Signed.Formula) (m : Nat) :=
  Tuple.result A (Reflection.variables m) (TupleCode.source k A m)
def denied (k : Nat) (A : Signed.Formula) (m : Nat) :=
  deniedCtx (Assemble.goal A (Reflection.variables m) (z A m)) (file k A m)

theorem logEq (k : Nat) (A : Signed.Formula) (ok : A.arity ≤ m) :
    eval (two m A.code) (log k) = term (file k A m) := TupleCode.contextEval k A ok

theorem savedEq (k : Nat) (A : Signed.Formula) (ok : A.arity ≤ m) :
    let g := denied k A m
    eval (two m A.code) (saved k) =
      params 0 (term (body A m)) (term (endCtx A m g)) (history A m g 0) := by
  have b : eval (two m A.code) (start k) = term (denied k A m) :=
    denyEq (targetEval A ok) (logEq k A ok)
  simp only [saved,runEval,varEq,consEval,coreEval A ok,b,zeroEval,packParams]
  exact downEq A (denied k A m) m 0 (Nat.le_refl _)

theorem endProofEq (k : Nat) (A : Signed.Formula) (ok : A.arity ≤ m) :
    eval (two m A.code) (endProof k) =
      term (Assemble.closeCore A m (z A m) (endCtx A m (denied k A m))) := by
  have e : eval (two m A.code) (ctx (saved k)) = term (endCtx A m (denied k A m)) := by
    simp only [ctx,firstEval,restEval,savedEq k A ok,params,sndNode,fstNode]
  exact baseEq (leastEval m _) (matrixEval m A) (DenialCode.exactCode m A ok) e

theorem treeEq (k : Nat) (A : Signed.Formula) (ok : A.arity ≤ m) :
    eval (two m A.code) (tree k) =
      term (Assemble.tree A (Reflection.variables m) (z A m) (file k A m)) := by
  rw [Assemble.tree,show (Reflection.variables m).length = m by simp [Reflection.variables]]
  have e := backEq A (denied k A m) m 0
  simp only [tree,firstEval,runEval,varEq,consEval,endProofEq k A ok,stack,restEval,
    savedEq k A ok,params,sndNode]
  exact (congrArg fstN e).trans (fstNode _ _)

def left (k : Nat) (A : Signed.Formula) (ok : A.arity ≤ m) :=
  let xs := Reflection.variables m
  Specialize.finishTree A xs (Specialize.arity A ok)
    (push (Assemble.goal A xs (z A m)) (file k A m))

theorem branchEq (k : Nat) (A : Signed.Formula) (ok : A.arity ≤ m) {t : Term 2}
    (ht : eval (two m A.code) t = term (left k A ok)) :
    eval (two m A.code) (cut k t) = term (TupleCode.branch k A ok) :=
  cutEq (targetEval A ok) (logEq k A ok) ht (treeEq k A ok)

def root (k : Nat) (t : Term 2) := RootCut.root k (TupleCode.script k (cut k t))
theorem rootEval (k : Nat) (A : Signed.Formula) (ok : A.arity ≤ m) {t : Term 2}
    (ht : eval (two m A.code) t = term (left k A ok)) :
    eval (two m A.code) (root k t) = program (Specialize.rootProgram k A ok) :=
  TupleCode.rootEval k A ok (branchEq k A ok ht)

end TimeTravelZF.Arithmetic.Certificate.GroupCode