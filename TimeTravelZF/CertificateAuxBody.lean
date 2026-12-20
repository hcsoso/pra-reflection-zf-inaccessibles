import TimeTravelZF.CertificateNumericMap

set_option autoImplicit false
set_option maxHeartbeats 25000
namespace TimeTravelZF.Arithmetic.Certificate.AuxCode
open Program Stopping Coding PRLogic PRA Scan Scan.MP Assembly
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open Inaccessible.Induction
open Indexed (W X fetch scan atKey evalScan)
open Target (choice choose previous previousL previousR cEq wrapEq pairEq)
variable {n : Nat} {Δ : List (Formula n)} {w x y : Term n}

open Inaccessible.Induction.Transfer TreeScan
open TreeScan.Library.Encode (val)

open Aux
open Target (raw l r wrapP c)
open Substitution (raised raisedSucc)
variable {m d k : Nat} {xs : List (Term n)}

def join (a b : Program 2) := wrapP 9 (pairCode.apply₂ a b)
theorem joinEq (a b : Program 2) (ρ : Fin 2 → Nat) :
    (join a b).eval ρ = node 9 (Coding.pair (a.eval ρ) (b.eval ρ)) := by
  rw [join,wrapEq,app₂,eval_pairCode]

def same := TriggerKeys.embedCode.apply₁ (Source.atomP ZF.Bisimulation.same)
def rep :=
  let i : Program 2 := .proj 0
  let index := pairCode.apply₂ (succ.apply₁ i) (.zero 2)
  let head := wrapP 5 (pairCode.apply₂ (wrapP 0 i) (.zero 2))
  wrapP 10 (join head (same.apply₁ index))

theorem sameEq (i j : Nat) :
    same.eval (Fin.cases (Coding.pair i j) Fin.elim0) = formulaCode (sameAt i j) := by
  rw [same,app₁,Source.eval_atomP,TriggerKeys.eval_embedCode]
  rfl
theorem repEq (j x : Nat) :
    rep.eval (two j x) = formulaCode (Rows.represents (.var j) j) := by
  rw [rep,wrapEq,joinEq,wrapEq,app₂,eval_pairCode,wrapEq,project,first₂,Symbol.zeroEval,
    app₁,app₂,eval_pairCode,Symbol.succEval,project,first₂,Symbol.zeroEval,sameEq]
  rfl

def least := (Source.render ZF.Bisimulation.templates).apply₁ EmbeddedCode.leastZF
def matrix := (Source.render ZF.Bisimulation.templates).apply₁ (ArithmeticTranslation.bodyAt valuePair)
def payload := join (least.apply₁ (.proj 0))
  (join matrix (wrapP 8 (signed.apply₂ (.proj 1) (.zero 2))))
theorem payloadEq (m : Nat) (A : Signed.Formula) :
    payload.eval (two m A.code) = formulaCode (Matrix.payload A m) := by
  rw [payload,joinEq,joinEq,wrapEq,app₁,app₂,project,project,first₂,last₂,Symbol.zeroEval,
    least,app₁,EmbeddedCode.leastEq,Source.eval_render,Rows.translateLeast,matrix,
    app₁,ArithmeticTranslation.eval_bodyAt _ eval_valuePair,Source.eval_render]
  have h : signed.eval (two A.code 0) = formulaCode (ArithTransfer.numeric Signed.Term.var A) := signedEq A
  rw [h]
  rfl

def link := join rep (.proj 1)
def rows := Program.recNat (.proj 0 : Program 1) (link.apply₂ (.proj 0) (.proj 1))
theorem grow (j b : Nat) :
    rows.eval (two (j+1) b) = link.eval (two j (rows.eval (two j b))) :=
  (TupleCode.recNext _ b j).trans (BookCode.onTwo link j _ b)
theorem rowsEq (j : Nat) (B : F) :
    rows.eval (two j (formulaCode B)) = formulaCode (Matrix.rows j B) := by
  induction j with
  | zero => rfl
  | succ j ih => rw [grow,link,joinEq,repEq,project,last₂,ih]; rfl

def body := rows.apply₂ (.proj 0) payload
theorem bodyEq (m : Nat) (A : Signed.Formula) :
    body.eval (two m A.code) = formulaCode (Specialize.body A m) := by
  rw [body,app₂,project,first₂,payloadEq,rowsEq]; rfl

def wrap (i : Nat) := Program.recNat (.proj 0 : Program 1)
  (nodeCode.apply₂ (constNat 3 i) (.proj 1))
theorem wrapNext (i b j : Nat) :
    (wrap i).eval (two (j+1) b) = node i ((wrap i).eval (two j b)) := by
  rw [wrap,TupleCode.recNext,app₂,eval_nodeCode,eval_constNat,project,second₃]
theorem objectsEq (j : Nat) (B : F) :
    (wrap 10).eval (two j (formulaCode B)) = formulaCode (Matrix.objects j B) := by
  induction j with
  | zero => rfl
  | succ j ih => rw [wrapNext,ih]; rfl
theorem numbersEq (j : Nat) (B : F) :
    (wrap 11).eval (two j (formulaCode B)) = formulaCode (Matrix.numbers j B) := by
  induction j with
  | zero => rfl
  | succ j ih => rw [wrapNext,ih]; rfl

def base := (wrap 10).apply₂ (succ.apply₁ (.proj 0)) body
theorem baseEq (m : Nat) (A : Signed.Formula) :
    base.eval (two m A.code) = formulaCode (Specialize.base A m) := by
  rw [base,app₂,Symbol.succEval,project,first₂,bodyEq,objectsEq]; rfl

end TimeTravelZF.Arithmetic.Certificate.AuxCode