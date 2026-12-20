import TimeTravelZF.CertificateObjectDown

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.ObjectCode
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
open InstanceCode (Slots)
open GroupCode (opEq operation unaryEval deny denyEq cutEq varEq)
open Aux
variable {k j d : Nat} {xs todo : List (Term n)}
open ChainCode (translate translateEq)
variable {r : Nat} {ρ : Fin r → Nat} {u : Term r} {B : F} {g : Term n} {s : Nat}

def body : Term 2 := .binary AuxCode.body (.var 0) (.var 1)
def start (k : Nat) := ctx (ChainCode.saved k)
def saved (k : Nat) :=
  Term.binary (TupleCode.run down) Uniform.width
    (cons Uniform.width (cons body (cons (start k) .zero)))
def bottom (a g _ _ : Term n) := clashCell a g
def finish (k : Nat) :=
  let a := translate .zero body .zero
  let c := ctx (saved k)
  operation bottom a c a c
def proof (k : Nat) :=
  first (.binary (TupleCode.run ChainCode.back) Uniform.width (cons (finish k) (stack (saved k))))

theorem widthEval (m e : Nat) : eval (two m e) Uniform.width = m+1 := rfl
theorem bodyEval (m : Nat) (A : Signed.Formula) :
    eval (two m A.code) body = formulaCode (Specialize.body A m) :=
  (Layout.generic _ _ _).trans (AuxCode.bodyEq _ _)

theorem size (A : Signed.Formula) (ok : A.arity ≤ m) :
    (Specialize.body A m).num ≤ (Reflection.variables m).length := by
  simpa only [Reflection.variables,List.length_ofFn] using ChainCode.bodyNum A ok

theorem savedEval (k : Nat) (A : Signed.Formula) (ok : A.arity ≤ m) :
    let b := Specialize.body A m
    let v := Reflection.variables m
    let c := ChainCode.lastCtx k A m
    eval (two m A.code) (saved k) =
      init 0 b (endCtx b v (m+1) c) (history b v (m+1) c 0) := by
  simp only [saved,runEval,widthEval,consEval,bodyEval,start,ChainCode.contextEval k A ok,
    zeroEval,packParams]
  exact downEq (InstanceCode.full m) (size A ok) (m+1) (ChainCode.lastCtx k A m) 0

theorem bottomEval {a c : Term n} {v : Term r}
    (ha : eval ρ u = term a) (hc : eval ρ v = term c) :
    eval ρ (operation bottom u v u v) = term (clashCell a c) := by
  refine opEq ha hc ha hc ?_
  simp only [bottom,clashCell,Stock.cellTerm,tagTerm,Term.subst_binary,Term.subst_zero,
    Pattern.substNum,Term.subst]
  rfl

theorem finishEval (k : Nat) (A : Signed.Formula) (ok : A.arity ≤ m) :
    let b := Specialize.body A m
    let v := Reflection.variables m
    let c := ChainCode.lastCtx k A m
    eval (two m A.code) (finish k) =
      term (clashCell (Specialize.formula v 0 b) (endCtx b v (m+1) c)) := by
  dsimp only
  refine bottomEval (translateEq (d := 0) (InstanceCode.full m) (size A ok) rfl (bodyEval m A) rfl) ?_
  simp only [ctx,firstEval,restEval,savedEval k A ok,init,params,sndNode,fstNode]

theorem proofEval (k : Nat) (A : Signed.Formula) (ok : A.arity ≤ m) :
    eval (two m A.code) (proof k) = term (ChainCode.proof k A m) := by
  have e := backEq (Specialize.body A m) (Reflection.variables m) (m+1) (ChainCode.lastCtx k A m) 0
  simp only [proof,firstEval,runEval,consEval,widthEval,finishEval k A ok,stack,restEval,
    savedEval k A ok,init,params,sndNode]
  exact (congrArg fstN e).trans (fstNode _ _)

def chain (k : Nat) := ChainCode.resume k (proof k)
theorem chainEval (k : Nat) (A : Signed.Formula) (ok : A.arity ≤ m) :
    eval (two m A.code) (chain k) = term (BookCode.chain k A m) :=
  ChainCode.resumeEval k A ok (proofEval k A ok)

def root (k : Nat) (v : Term 2) := ChainCode.root k v (proof k)
theorem rootEval (k : Nat) (A : Signed.Formula) (ok : A.arity ≤ m) {v : Term 2}
    (hv : eval (two m A.code) v = program (BookCode.address A ok)) :
    eval (two m A.code) (root k v) = program (Specialize.rootProgram k A ok) :=
  ChainCode.rootEval k A ok hv (proofEval k A ok)

end TimeTravelZF.Arithmetic.Certificate.ObjectCode