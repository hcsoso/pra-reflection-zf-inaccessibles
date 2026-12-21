import TimeTravelZF.CertificateRouteClassify

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.AnswerCode
open Program Stopping Coding PRLogic PRA Scan Scan.MP Assembly
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open Template (Row HistoryRow pairMove)
open Walk (Action)
variable {n : Nat} {Δ : List (Formula n)} {w g a b t x y p : Term n}
variable {L : HistoryInduction.Language} {f : Program 1}
set_option maxHeartbeats 2000000

namespace Route

open TreeScan.Travel.Inputs (Test.termEq)
open Inaccessible.Deduction.Permanent.Merge.Reserve.History (numberSubst)
open TreeScan.Travel.Inputs.Test (correct)
variable {s e u r : Term n}


namespace Enumeration
open Plan Translation
open Aux.Replay.Numeric.Internal.TreeScan.Travel.Agreement hiding project
open Indexed (X W fetch scan)

open TreeScan.Travel (cat drop catCons)
open TreeScan.Travel.Placement (joinLaw joinRules dropWidth)
variable {d i j l r : Term n}

open TreeScan (replaceBound diffLive incBound)
open TreeScan.Travel.Anchor (sizeLaw sizeRules)

open Bounds (inForm)
open Script.Scan (needLive nonzeroTerm)
open ArityProgram (formulaArity)
variable {C : Formula n}



def frame (x d w : Term n) := pack x d w
def fork (q a b : Term n) := Term.ternary .ifZero q a b
def diff (x y : Term n) := Term.binary .sub x y

def lowFork (h : Proof Δ (lower y x)) (a b : Term n) :
    Proof Δ (.eq (fork (diff x y) a b) a) :=
  (mapThree .ifZero ((mapTwo .sub (.refl x) h.symmEq).eqTrans (subBound _ _))
    (.refl _) (.refl _)).eqTrans (zeroBranch _ _)

def highFork (h : Proof Δ (lower x (.unary .succ y))) (a b : Term n) :
    Proof Δ (.eq (fork (diff x y) a b) b) :=
  (mapThree .ifZero ((zeroCases _).impElim (diffLive h))
    (.refl _) (.refl _)).eqTrans (succBranch _ _ _)

def chooseChild (l r d w j : Term n) :=
  let mid := finish (descend d) l
  fork (diff mid j) (frame r mid w) (frame l (descend d) w)

def childAt (tag a d w j : Term n) :=
  fork (diff tag .one) (frame a (descend d) w)
    (fork (diff tag (.numeral 2))
      (chooseChild (.unary .leftCode a) (.unary .rightCode a) d w j)
      (frame a (descend d) (.unary .succ w)))

def move (x d w j : Term n) :=
  fork (diff j (.unary .succ d)) (frame x d w) (childAt (head x) (rest x) d w j)

def chooseMove {l' r' : Term n} (d w j : Term n)
    (el : Proof Δ (.eq l l')) (er : Proof Δ (.eq r r')) :
    Proof Δ (.eq (chooseChild l r d w j) (chooseChild l' r' d w j)) := by
  have p := mapTwo .add (.refl (descend d)) (mapOne Lists.size (mapOne entries el))
  exact mapThree .ifZero (mapTwo .sub p (.refl j))
    (mapTwo .nodeCode er (mapTwo .nodeCode p (.refl w))) (mapTwo .nodeCode el (.refl _))

def childMove {a' b' : Term n} (d w j : Term n)
    (ha : Proof Δ (.eq a a')) (hb : Proof Δ (.eq b b')) :
    Proof Δ (.eq (childAt a b d w j) (childAt a' b' d w j)) :=
  mapThree .ifZero (mapTwo .sub ha (.refl _)) (mapTwo .nodeCode hb (.refl _))
    (mapThree .ifZero (mapTwo .sub ha (.refl _))
      (chooseMove d w j (mapOne .leftCode hb) (mapOne .rightCode hb))
      (mapTwo .nodeCode hb (.refl _)))

def moving (h : Proof Δ (lower j (descend d))) (w : Term n)
    (eq : Proof Δ (.eq x (cons a b))) :
    Proof Δ (.eq (move x d w j) (childAt a b d w j)) :=
  (highFork h _ _).eqTrans (childMove d w j
    ((mapOne tailP eq).eqTrans (pairFields.tailNode _ _))
    ((mapOne headP eq).eqTrans (pairFields.headNode _ _)))

def moveNeg (h : Proof Δ (lower j (descend d))) (w : Term n)
    (eq : Proof Δ (.eq x (cons .one a))) :
    Proof Δ (.eq (move x d w j) (frame a (descend d) w)) :=
  (moving h w eq).eqTrans (lowFork (withinSelf .one) _ _)

def moveBind (h : Proof Δ (lower j (descend d))) (w : Term n)
    (eq : Proof Δ (.eq x (cons (.numeral 3) a))) :
    Proof Δ (.eq (move x d w j) (frame a (descend d) (.unary .succ w))) :=
  (moving h w eq).eqTrans ((highFork (withinNext (withinSelf (.numeral 2))) _ _).eqTrans
    (highFork (withinSelf (.numeral 3)) _ _))

def movePair (h : Proof Δ (lower j (descend d))) (w : Term n)
    (eq : Proof Δ (.eq x (split (.numeral 2) l r))) :
    Proof Δ (.eq (move x d w j) (chooseChild l r d w j)) :=
  (moving h w eq).eqTrans ((highFork (withinSelf (.numeral 2)) _ _).eqTrans
    ((lowFork (withinSelf (.numeral 2)) _ _).eqTrans
      (chooseMove d w j (pairFields.left _ _) (pairFields.right _ _))))

end Enumeration
end Route
end TimeTravelZF.Arithmetic.Certificate.AnswerCode