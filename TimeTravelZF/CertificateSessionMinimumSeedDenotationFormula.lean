import TimeTravelZF.CertificateSessionMinimumRootActual
import TimeTravelZF.CertificateQuoteTerms
import TimeTravelZF.CertificateFormInduction

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.SeedDenotation
open Program PRLogic PRA Scan Scan.MP
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open Aux.Replay.Numeric.Internal.TreeScan.Travel.Agreement hiding project
open Assembly
open Indexed (X W fetch scan)
open Translation (split leftAt rightAt fromLeft fromRight fromTail fromDeeper)
open DenialCode (termP atomP formP)
variable {n : Nat} {Δ : List (Formula n)}
variable {w v z x y a b d m i : Term n}
set_option maxHeartbeats 1000000

def translated (x d : Term n) := Term.binary formP x d
def atomic (x d : Term n) := Term.binary atomP x d
def arithmetic (x d : Term n) := Term.binary termP x d

def tag (i : Nat) (x : Term n) := Translation.bin (program .nodeCode) (.numeral (Target.N i)) x
def pair (x y : Term n) := Translation.bin (program .pairCode) x y

def tagEq {p : Program 2} (i : Nat) (h : Proof Δ (.eq (.app p (slots a b)) x)) :
    Proof Δ (.eq (.app (DenialCode.tagged i p) (slots a b)) (tag i x)) :=
  binaryAt _ (constantAt _ _) h

def pairEq {p q : Program 2}
    (l : Proof Δ (.eq (.app p (slots a b)) x)) (r : Proof Δ (.eq (.app q (slots a b)) y)) :
    Proof Δ (.eq (.app (DenialCode.paired p q) (slots a b)) (pair x y)) :=
  binaryAt _ l r

def numeralEq (i : Nat) :
    Proof Δ (.eq (.numeral (Target.N i)) (Pattern.expr (fun j => cons .zero (.numeral j.val))
      (Term.numeral (n := 0) i))) := by
  rw [Target.numeralEq i 0]
  exact AnswerCode.exprEq _

def tagOk (i : Nat) (h : Proof Δ (expression w x)) : Proof Δ (expression w (tag i x)) :=
  appTwo .nodeCode (moveExpr (numeralEq _) (Pattern.exprProof _ (fun j => Fin.elim0 j) _)) h

def pairOk (h : Proof Δ (expression w x)) (r : Proof Δ (expression w y)) :
    Proof Δ (expression w (pair x y)) := appTwo .pairCode h r

def atomEq (x d : Term n) :
    Proof Δ (.eq (translated (cons .zero x) d) (atomic x d)) := by
  let s := DenialCode.formStepFor atomP
  let z := cons .zero x
  refine (unfoldAt s z d).eqTrans (branchHit _ 0 ?_)
  exact binaryComp atomP _ _ _ (MP.right (sourceAt s z d)) (depthAt s z d)

def negEq (x d : Term n) :
    Proof Δ (.eq (translated (cons .one x) d) (tag 8 (translated x d))) := by
  let s := DenialCode.formStepFor atomP
  refine (unfoldAt s _ d).eqTrans (branchSkip (i := 0) (j := 1) (by decide) _ (branchHit _ 1 ?_))
  exact tagEq 8 (fromTail s .one x d)

def andEq (x y d : Term n) :
    Proof Δ (.eq (translated (split (.numeral 2) x y) d) (tag 9 (pair (translated x d) (translated y d)))) := by
  let s := DenialCode.formStepFor atomP
  let i := Term.numeral (n := n) 2
  refine (unfoldAt s _ d).eqTrans (branchSkip (i := 0) (j := 2) (by decide) _
    (branchSkip (i := 1) (by decide) _ (branchHit _ 2 ?_)))
  exact tagEq 9 (pairEq (fromLeft s i x y d) (fromRight s i x y d))

def exEq (x d : Term n) :
    Proof Δ (.eq (translated (cons (.numeral 3) x) d)
      (tag 11 (translated x (.unary .succ d)))) := by
  let s := DenialCode.formStepFor atomP
  refine (unfoldAt s _ d).eqTrans (branchSkip (i := 0) (j := 3) (by decide) _
    (branchSkip (i := 1) (by decide) _ (branchSkip (i := 2) (by decide) _ ?_)))
  exact tagEq 11 (fromDeeper s (.numeral 3) x d)

def sameEq (x y d : Term n) :
    Proof Δ (.eq (atomic (split .zero x y) d) (tag 6 (pair (arithmetic x d) (arithmetic y d)))) := by
  let s := DenialCode.atomStepFor termP
  let z := split .zero x y
  have w := depthAt (Δ := Δ) s z d
  refine (unfoldAt s z d).eqTrans (branchHit _ 0 ?_)
  exact tagEq 6 (pairEq (binaryComp termP _ _ _ (leftAt s .zero x y d) w)
    (binaryComp termP _ _ _ (rightAt s .zero x y d) w))

def smallerEq (x y d : Term n) :
    Proof Δ (.eq (atomic (split .one x y) d) (tag 7 (pair (arithmetic x d) (arithmetic y d)))) := by
  let s := DenialCode.atomStepFor termP
  let z := split .one x y
  have w := depthAt (Δ := Δ) s z d
  refine (unfoldAt s z d).eqTrans (branchSkip (i := 0) (j := 1) (by decide) _ ?_)
  exact tagEq 7 (pairEq (binaryComp termP _ _ _ (leftAt s .one x y d) w)
    (binaryComp termP _ _ _ (rightAt s .one x y d) w))

end TimeTravelZF.Arithmetic.Certificate.SeedDenotation
