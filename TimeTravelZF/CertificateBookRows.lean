import TimeTravelZF.CertificateGroupCut

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.BookCode
open Program Stopping Coding PRLogic PRA Scan Scan.MP Assembly
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open Inaccessible.Induction
open Indexed (W X fetch scan atKey evalScan)
open Target (choice choose previous previousL previousR cEq wrapEq pairEq)
variable {n : Nat} {Δ : List (Formula n)} {w x y : Term n}

open Inaccessible.Induction.Transfer TreeScan
open TreeScan.Library.Encode (val)
open Source.Quote (form lit num mk)
open SourceProgram (P)
open Pattern (eval)
variable {m : Nat}
open SourceProgram (tagged taggedEq paired pairedEq tagCode pairCodeOf tagEq mkEq literal literalEq)
open Aux ZF.Bisimulation
open Script.Counter (matrixCode block bindRev omegaCode)

def variableP := tagged 0 (literal.apply₁ (.proj 0))
def same := EmbeddedCode.sameP.apply₁ (pairCode.apply₂ (succ.apply₁ (.proj 0 : P)) (.zero 2))
def rep := tagged 10 (tagged 9 (paired (tagged 5 (paired variableP (Target.c (program (lit 0))))) same))
def link := tagged 9 (paired rep (.proj 1))
def rows := Program.recNat (.proj 0 : Program 1) (link.apply₂ (.proj 0) (.proj 1))

theorem varEq (j x : Nat) :
    variableP.eval (two j x) = program (num (.var j)) := by
  rw [variableP,taggedEq,app₁,project,first₂,literalEq,SourceProgram.tagEq]
  rfl
theorem sameEq (j x : Nat) :
    same.eval (two j x) = program (form (sameAt (j+1) 0)) := by
  rw [same,app₁,app₂,eval_pairCode,Symbol.succEval,project,first₂,Symbol.zeroEval]
  exact EmbeddedCode.sameValue _ _
theorem repEq (j x : Nat) :
    rep.eval (two j x) = program (form (Rows.represents (.var j) j)) := by
  rw [rep,taggedEq,taggedEq,pairedEq,taggedEq,pairedEq,varEq,cEq,sameEq,
    mkEq,SourceProgram.tagEq,mkEq,SourceProgram.tagEq,SourceProgram.tagEq]
  rfl

theorem onTwo (f : P) (j x b : Nat) :
    (f.apply₂ (.proj 0) (.proj 1)).eval (three j x b) = f.eval (two j x) := by
  rw [app₂,project,project,first₃,second₃]

theorem grow (j b : Nat) :
    rows.eval (two (j+1) b) = link.eval (two j (rows.eval (two j b))) :=
  (TupleCode.recNext _ b j).trans (onTwo link j _ b)

theorem rowsEq (j : Nat) (B : F) :
    rows.eval (two j (program (form B))) = program (form (Matrix.rows j B)) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [grow,link,taggedEq,pairedEq,repEq,project,last₂,ih,mkEq,SourceProgram.tagEq]
    rfl

def payload := tagged 9 (paired (EmbeddedCode.least.apply₁ (.proj 0))
  (tagged 9 (paired EmbeddedCode.matrix (tagged 8 (SourceProgram.generator.apply₁ (.proj 1))))))
def body := rows.apply₂ (.proj 0) payload
theorem payloadEq (m : Nat) (A : Signed.Formula) :
    payload.eval (two m A.code) = program (form (Matrix.payload A m)) := by
  rw [payload,taggedEq,pairedEq,taggedEq,pairedEq,taggedEq,app₁,app₁,project,project,
    first₂,last₂,EmbeddedCode.leastValue,EmbeddedCode.matrixValue,SourceProgram.generatorEq,
    SourceProgram.tagEq,mkEq,SourceProgram.tagEq,mkEq,SourceProgram.tagEq]
  rfl
theorem bodyEq (m : Nat) (A : Signed.Formula) :
    body.eval (two m A.code) = program (form (Specialize.body A m)) := by
  rw [body,app₂,project,first₂,payloadEq,rowsEq]
  rfl

end TimeTravelZF.Arithmetic.Certificate.BookCode