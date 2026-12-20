import TimeTravelZF.CertificateReduction

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Assembly
open Program PRLogic PRA Scan Scan.MP
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open Aux.Replay.Numeric.Internal.TreeScan.Travel.Agreement hiding project
open Indexed (X W fetch scan)
variable {n : Nat} {Δ : List (Formula n)}
variable {w v z x y a b : Term n} {s f k : Program 2}

def expression (w x : Term n) := Formula.eq (.binary Expression.valid x w) .one
def equals (x y : Term n) := cons .one (cons x y)

def equalsOk (l : Proof Δ (expression w x)) (r : Proof Δ (expression w y)) :
    Proof Δ (well w (equals x y)) := by
  let a := equals x y
  let xs := env Sentence.step a w
  have i := MP.right (sourceAt (Δ := Δ) Sentence.step a w)
  have d := depthAt (Δ := Δ) Sentence.step a w
  have u := (binaryComp Expression.valid _ _ xs (MP.left i) d).eqTrans l
  have v := (binaryComp Expression.valid _ _ xs (MP.right i) d).eqTrans r
  refine sent (i := 1) select rfl (branchSkip (i := 0) (by decide) _ (branchHit _ 1 ?_))
  exact takeSucc Symbol.tail (.zero 2) _ xs (i.eqTrans (nodeEq _ _))
    (matched u (constantAt 1 xs) (matched v (constantAt 1 xs) (constantAt 1 xs)))

def quantifier (j : Nat) (h : Proof Δ (well (.unary .succ w) a)) :
    Proof Δ (gets Sentence.step Sentence.quantifier (cons (.numeral j) a) w .one) := by
  let b := cons (.numeral j) a
  have d := depthAt (Δ := Δ) Sentence.step b w
  have u := unaryComp .succ _ (env Sentence.step b w) d
  exact (prior (MP.right (sourceAt Sentence.step b w)) u
    (WidthScan.deeper w (rightBound _ _))).eqTrans h

def allOk (h : Proof Δ (well (.unary .succ w) a)) :
    Proof Δ (well w (cons (.numeral 4) a)) :=
  sent (i := 4) select rfl (branchSkip (i := 0) (by decide) _
    (branchSkip (i := 1) (by decide) _
    (branchSkip (i := 2) (by decide) _
    (branchSkip (i := 3) (by decide) _
    (branchHit _ 4 (quantifier 4 h))))))

def exOk (h : Proof Δ (well (.unary .succ w) a)) :
    Proof Δ (well w (cons (.numeral 5) a)) :=
  sent (i := 5) select rfl (branchSkip (i := 0) (by decide) _
    (branchSkip (i := 1) (by decide) _
    (branchSkip (i := 2) (by decide) _
    (branchSkip (i := 3) (by decide) _
    (branchSkip (i := 4) (by decide) _
    (branchHit _ 5 (quantifier 5 h)))))))

end TimeTravelZF.Arithmetic.Certificate.Assembly