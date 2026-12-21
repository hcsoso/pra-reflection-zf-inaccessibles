import TimeTravelZF.CertificateOperandBinary

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.ClaimCode
open Program Stopping Coding PRLogic PRA Scan Scan.MP Assembly
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open Inaccessible.Induction
open Indexed (W X fetch scan atKey evalScan)
open Target (choice choose previous previousL previousR cEq wrapEq pairEq)
variable {n : Nat} {Δ : List (Formula n)} {w x y a b d i : Term n}

namespace Operand
open Template (Row)
open TreeScan.Travel.Inputs (Test.termEq)
open Inaccessible.Deduction.Permanent.Merge.Reserve.History (numberSubst)
variable {g p j k : Term n}
set_option maxHeartbeats 1500000


open TreeScan (tagTerm joinCode)
open TreeScan.Library.Eval (atCode)
open TreeScan
open TreeScan.Library
open Path (component componentOk unary fromEnv)
open Path.ArithmeticRead (directValid)
open SourceProgram.Checked (quotedTerm quotedPair quotedOk normalized runOk)
open Script.Scan (needLive nonzeroTerm liveEq)
open ArityProgram (termArity)
open Bounds (inTerm)
open Translation (split)
open Walk (Action)
open Template (pairMove)
variable {f t u v z : Term n}

namespace Closure
open TreeScan.Library.Partial (protectSlot zeroSlot)
open TreeScan.Library.Partial.Walk (code)
open TreeScan.Travel.Agreement.ProofTree.Depth.Truth (fact holds cmp)

def close (x f : Term n) := Term.binary Partial.closeCode x (Partial.request 0 f)
def known (x f : Term n) := Formula.eq (close x f) (tagTerm 0 (atCode x f))

def protect (i f : Term n) :
    Proof Δ (.eq (.binary protectSlot i (Partial.request 0 f)) (tagTerm 0 (Env.get f i))) := by
  let ys := slots i (Partial.request 0 f)
  have e : Proof Δ (.eq (.app (.proj 0) ys) i) := .equation (.proj 0 ys)
  have p : Proof Δ (.eq (.app (.proj 1) ys) (Partial.request 0 f)) := .equation (.proj 1 ys)
  have l := (unaryComp .leftCode _ ys p).eqTrans (pairFields.left _ _)
  have r := (unaryComp .rightCode _ ys p).eqTrans (pairFields.right _ _)
  have test := (binaryComp .sub _ _ ys l e).eqTrans (zeroSub i)
  have out := (binaryComp .sub _ _ ys e l).eqTrans (subZero i)
  exact takeZero _ _ _ ys test (fixedEq 0 (binaryComp getDefault _ _ ys r out))

def slot (i f : Term n) : Proof Δ (known (tagTerm 0 i) f) :=
  (Partial.lowEq protectSlot zeroSlot _ _).eqTrans ((protect i f).eqTrans
    (mapTwo .nodeCode (.refl _) (Eval.variableEq i f).symmEq))

def literal (i f : Term n) : Proof Δ (known (tagTerm 1 i) f) := by
  let ys := slots i (Partial.request 0 f)
  exact (Partial.highEq protectSlot zeroSlot _ _).eqTrans
    ((fixedEq 0 (.equation (.zero ys))).eqTrans
      (mapTwo .nodeCode (.refl _) (Eval.zeroEq i f).symmEq))

def succ (h : Proof Δ (known a f)) : Proof Δ (known (tagTerm 2 a) f) :=
  (Partial.succEq protectSlot zeroSlot (t := .lit (atCode a f)) h).eqTrans
    (mapTwo .nodeCode (.refl _) (Eval.succEq a f).symmEq)

def add (l : Proof Δ (known a f)) (r : Proof Δ (known b f)) :
    Proof Δ (known (joinCode 3 a b) f) :=
  (Partial.binEq protectSlot zeroSlot false (t := .lit (atCode a f)) (u := .lit (atCode b f)) l r).eqTrans
    (mapTwo .nodeCode (.refl _) (Eval.addEq a b f).symmEq)

def mul (l : Proof Δ (known a f)) (r : Proof Δ (known b f)) :
    Proof Δ (known (joinCode 4 a b) f) :=
  (Partial.binEq protectSlot zeroSlot true (t := .lit (atCode a f)) (u := .lit (atCode b f)) l r).eqTrans
    (mapTwo .nodeCode (.refl _) (Eval.mulEq a b f).symmEq)

def change (e : Proof Δ (.eq x a)) (h : Proof Δ (known a f)) : Proof Δ (known x f) :=
  (mapTwo Partial.closeCode e (.refl _)).eqTrans (h.eqTrans
    (mapTwo .nodeCode (.refl _) (mapTwo numberValue e.symmEq (.refl _))))

end Closure

end Operand
end TimeTravelZF.Arithmetic.Certificate.ClaimCode