import TimeTravelZF.BoundaryIdentityClosure
import TimeTravelZF.BoundaryCopiedLevel
set_option autoImplicit false
namespace TimeTravelZF.Inaccessible.Deduction.Permanent
open Arithmetic Arithmetic.Program PRLogic PRA Stopping
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal Script.Scan TreeScan
open TreeScan.Travel TreeScan.Travel.Grid
variable {n k : Nat} {Δ : List (Formula n)} {b i j x y d a g c : Term n}

variable {N p u v s t r m : Term n}
open Target (packed savedPage runBatch)
open Source (cell)

namespace Merge
variable {z w q : Term n}

open Sequence.Journey (addr)
variable {l o f h : Term n}

namespace Reserve
variable {A B C D E F L H J : Term n}

namespace History
variable {R S : Term n}

namespace Generate
variable {policy : Program 3}

namespace Command
variable {cfg : Header n} {src : Row n} {e : Term n}

namespace Region
open Travel.Agreement.ProofTree.Depth




def readHeight (strict : Bool) (d : Term n) :=
  let j := fst (snd d)
  Term.ternary .ifZero (fst d) (if strict then j else .unary .succ j)
    (fst (.unary .pred (fst d)))

def cap (k : Nat) (b x : Term n) := readHeight true (Identity.atDot k x b)

def fixedHeight (strict : Bool) (b : Term n) (hx : Proof Δ (slotBound k x)) :
    Proof Δ (.eq (readHeight strict (Identity.atDot k x b))
      (if strict then x else .unary .succ x)) := by
  have dotEq := Identity.boundary b hx
  have idx := leftField (rightField dotEq)
  cases strict
  · exact (mapThree .ifZero (leftField dotEq) (mapOne .succ idx) (.refl _)).eqTrans (zeroBranch _ _)
  · exact (mapThree .ifZero (leftField dotEq) idx (.refl _)).eqTrans (zeroBranch _ _)

def rawHeight (strict : Bool) (hit : Proof Δ (Return.ordinary k b x a)) :
    Proof Δ (.eq (readHeight strict (Identity.atDot k x b)) (fst a)) := by
  have code := leftField (Identity.raw hit)
  have eq := leftField ((mapOne .pred code).eqTrans (predSucc _))
  exact (mapThree .ifZero code (.refl _) eq).eqTrans (succBranch _ _ _)

def heights (hx : Proof Δ (inBoard k b x)) :
    Proof Δ (.conj (.eq (readHeight false (Identity.atDot k x b)) (level k b x))
      (Internal.lower (level k b x) (cap k b x))) := by
  refine casesOf (P := Internal.lower x (.numeral k)) (Q := upper x (.numeral k))
    (Internal.compare x (.numeral k)) ?_ ?_
  · have le : Proof (Internal.lower x (.numeral k) :: Δ) (Internal.lower x (.numeral k)) := assumeEq
    have hit := actualSlot (PRA.under _ hx) le
    exact .conjIntro ((rawHeight false hit).eqTrans (rawLevel hit).symmEq)
      (replaceBound (rawLevel hit).symmEq (rawHeight true hit).symmEq (withinSelf _))
  · have lt : Proof (upper x (.numeral k) :: Δ) (slotBound k x) := PairRange.strictBound assumeEq
    exact .conjIntro ((fixedHeight false b lt).eqTrans (levelAt b lt).symmEq)
      (replaceBound (levelAt b lt).symmEq (fixedHeight true b lt).symmEq (withinNext (withinSelf _)))

def equalHeight (strict : Bool) (hx : Proof Δ (inBoard k u x)) (hy : Proof Δ (inBoard k b y))
    (h : Proof Δ (Identity.agree k u x b y)) :
    Proof Δ (.eq (readHeight strict (Identity.atDot k x u)) (readHeight strict (Identity.atDot k y b))) := by
  have left := Inputs.value (Identity.position hx)
  have right := Inputs.value (Identity.position hy)
  have head := (mapOne .leftCode left).symmEq.eqTrans ((Proof.conjLeft h).eqTrans (mapOne .leftCode right))
  have stamp := (mapOne .leftCode (mapOne .rightCode left)).symmEq.eqTrans
    ((Proof.conjRight h).eqTrans (mapOne .leftCode (mapOne .rightCode right)))
  have lev := mapOne .leftCode (mapOne .pred head)
  cases strict
  · exact mapThree .ifZero head (mapOne .succ stamp) lev
  · exact mapThree .ifZero head stamp lev

def transport (hx : Proof Δ (inBoard k u x)) (hy : Proof Δ (inBoard k b y))
    (h : Proof Δ (Identity.agree k u x b y)) :
    Proof Δ (.conj (.eq (level k u x) (level k b y)) (.eq (cap k u x) (cap k b y))) :=
  .conjIntro ((Proof.conjLeft (heights hx)).symmEq.eqTrans
    ((equalHeight false hx hy h).eqTrans (.conjLeft (heights hy)))) (equalHeight true hx hy h)

end Region
end Command
end Generate
end History
end Reserve
end Merge
end TimeTravelZF.Inaccessible.Deduction.Permanent
