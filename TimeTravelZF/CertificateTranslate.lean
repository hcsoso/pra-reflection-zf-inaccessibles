import TimeTravelZF.CertificateSubtrees

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Translation
open Program PRLogic PRA Scan Scan.MP
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open Aux.Replay.Numeric.Internal.TreeScan.Travel.Agreement hiding project
open Assembly
open Indexed (X W fetch scan)
variable {n : Nat} {Δ : List (Formula n)}
variable {w v z x y a b : Term n} {s f k : Program 2}


def translated (x d : Term n) := Term.binary Target.formP x d
def atomic (x d : Term n) := Term.binary Target.atomP x d
def arithmetic (x d : Term n) := Term.binary Target.termP x d

def atomEq (x d : Term n) :
    Proof Δ (.eq (translated (cons .zero x) d) (atomic x d)) := by
  let s := Target.formStep
  let z := cons .zero x
  refine (unfoldAt s z d).eqTrans (branchHit _ 0 ?_)
  exact binaryComp Target.atomP _ _ _ (MP.right (sourceAt s z d)) (depthAt s z d)

def negEq (x d : Term n) :
    Proof Δ (.eq (translated (cons .one x) d) (Assembly.neg (translated x d))) := by
  let s := Target.formStep
  let z := cons .one x
  have b := (constantAt (Coding.node 0 0) (env s z d) (Δ := Δ)).eqTrans (nodeNumeral 0 0)
  refine (unfoldAt s z d).eqTrans (branchSkip (i := 0) (j := 1) (by decide) _ (branchHit _ 1 ?_))
  exact wrapAt 3 (pairAt (fromTail s .one x d) b)

def andEq (x y d : Term n) :
    Proof Δ (.eq (translated (split (.numeral 2) x y) d) (conj (translated x d) (translated y d))) := by
  let s := Target.formStep
  let i := Term.numeral (n := n) 2
  refine (unfoldAt s _ d).eqTrans (branchSkip (i := 0) (j := 2) (by decide) _
    (branchSkip (i := 1) (by decide) _ (branchHit _ 2 ?_)))
  exact wrapAt 2 (pairAt (fromLeft s i x y d) (fromRight s i x y d))

def exEq (x d : Term n) :
    Proof Δ (.eq (translated (cons (.numeral 3) x) d)
      (cons (.numeral 5) (translated x (.unary .succ d)))) := by
  let s := Target.formStep
  refine (unfoldAt s _ d).eqTrans (branchSkip (i := 0) (j := 3) (by decide) _
    (branchSkip (i := 1) (by decide) _ (branchSkip (i := 2) (by decide) _ ?_)))
  exact wrapAt 5 (fromDeeper s (.numeral 3) x d)

end TimeTravelZF.Arithmetic.Certificate.Translation