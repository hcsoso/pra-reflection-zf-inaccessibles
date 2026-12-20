import TimeTravelZF.CertificateProjectedEquations

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.TupleSyntax
open Program PRLogic PRA Scan Scan.MP
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open Aux.Replay.Numeric.Internal.TreeScan.Travel.Agreement hiding project
open Assembly
open Indexed (X W fetch scan)
variable {n : Nat} {Δ : List (Formula n)}
variable {w v z x y a b : Term n} {s f k : Program 2}


open Translation (split)
open Script.Scan (liveEq)

def termAt (w d x : Term n) := expression (.unary .succ w) (arithmetic x d)
def atomAt (w d x : Term n) := well (.unary .succ w) (atomic x d)
def formAt (w d x : Term n) := well (.unary .succ w) (translated x d)

def moveWell (e : Proof Δ (.eq x y)) (h : Proof Δ (well w y)) :
    Proof Δ (well w x) :=
  (mapTwo Sentence.valid e (.refl _)).eqTrans h

def varCase (x d : Term n) (lt : Proof Δ (lower w d)) :
    Proof Δ (termAt w d (cons .zero x)) := by
  refine casesOf (zeroCases (.binary .sub d x)) ?_ ?_
  · exact moveExpr (freeEq x d (.logical (.premise .zero)))
      (ClaimCode.readOk _ (TreeScan.incBound (PRA.under _ lt)))
  · let z := Term.binary .sub d x
    let E := Formula.eq z (.unary .succ (.unary .pred z))
    have e : Proof (E :: Δ) E := .logical (.premise .zero)
    exact moveExpr (localEq (a := .unary .pred (.binary .sub d x)) x d (.logical (.premise .zero)))
      (variableOk (TreeScan.extendBound (withinNext (PRA.under _ lt))
        (TreeScan.bigger (liveEq e.symmEq (.succNotZero _)))))

def zeroCase (w d : Term n) : Proof Δ (termAt w d (cons .one .zero)) :=
  moveExpr (zeroEq d) (literalOk _)
def succCase (h : Proof Δ (termAt w v x)) :
    Proof Δ (termAt w v (cons (.numeral 2) x)) :=
  moveExpr (succEq x v) (appOne .succ h)
def addCase (h : Proof Δ (termAt w v x)) (r : Proof Δ (termAt w v y)) :
    Proof Δ (termAt w v (split (.numeral 3) x y)) :=
  moveExpr (addEq x y v) (appTwo .add h r)
def mulCase (h : Proof Δ (termAt w v x)) (r : Proof Δ (termAt w v y)) :
    Proof Δ (termAt w v (split (.numeral 4) x y)) :=
  moveExpr (mulEq x y v) (appTwo .mul h r)

def sameCase (h : Proof Δ (termAt w v x)) (r : Proof Δ (termAt w v y)) :
    Proof Δ (atomAt w v (split .zero x y)) :=
  moveWell (sameEq x y v) (equalsOk h r)
def smallerCase (h : Proof Δ (termAt w v x)) (r : Proof Δ (termAt w v y)) :
    Proof Δ (atomAt w v (split .one x y)) :=
  moveWell (smallerEq x y v) (negOk (equalsOk (appTwo .sub r h) (literalOk _)))

def atomCase (h : Proof Δ (atomAt w v x)) :
    Proof Δ (formAt w v (cons .zero x)) :=
  moveWell (atomEq x v) h
def negCase (h : Proof Δ (formAt w v x)) :
    Proof Δ (formAt w v (cons .one x)) :=
  moveWell (negEq x v) (negOk h)
def andCase (h : Proof Δ (formAt w v x)) (r : Proof Δ (formAt w v y)) :
    Proof Δ (formAt w v (split (.numeral 2) x y)) :=
  moveWell (andEq x y v) (andOk h r)
def exCase (h : Proof Δ (formAt (.unary .succ w) (.unary .succ v) x)) :
    Proof Δ (formAt w v (cons (.numeral 3) x)) :=
  moveWell (exEq x v) (exOk h)

end TimeTravelZF.Arithmetic.Certificate.TupleSyntax