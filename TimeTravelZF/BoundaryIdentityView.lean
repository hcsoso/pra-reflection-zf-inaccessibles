import TimeTravelZF.BoundaryRegularSealCheck
import TimeTravelZF.TripAgreementProofTreeDepthColorClosure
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

namespace Identity
open Travel.Agreement.ProofTree.Depth
variable {T U V M O W X Y Z I : Term n}

/-- Only the two fields read by the old color checker are needed.
Zero in the first field is reserved for a permanent boundary. -/
def fixed (x : Term n) := pair .zero (pair x .zero)
def label (i f t : Term n) := pair (.unary .succ (pair i f)) (pair t .zero)
def project (x a : Term n) :=
  let r := Term.unary .pred a
  Term.ternary .ifZero a (fixed x) (label (fst r) (fst (snd r)) (fst (snd (snd r))))
def atDot (k : Nat) (x b : Term n) := project x (.binary (Machine.ordinary k) b x)
def reader (k : Nat) : Program 2 := Inputs.Test.term (atDot k (.var 0) (.var 1))
def colors (k : Nat) (b : Term n) := mapped (reader k) (indices (width k b)) b
def view (k : Nat) (b : Term n) := pair .zero (pair (colors k b) .zero)

def readEq (k : Nat) (x b : Term n) :
    Proof Δ (.eq (.binary (reader k) x b) (atDot k x b)) := by
  have e : (atDot k (.var 0) (.var 1)).subst (args x b) = atDot k x b := by
    simp only [atDot,project,fixed,label,pair,fst,snd,Term.subst_ternary,Term.subst_binary,
      Term.subst_unary,Term.subst_zero,Term.subst]
    all_goals rfl
  rw [← e]
  exact Inputs.Test.termEq (args x b) _

def dotsEq (k : Nat) (b : Term n) :
    Proof Δ (.eq (Travel.dots (view k b)) (colors k b)) :=
  (mapOne .leftCode (pairFields.right _ _)).eqTrans (pairFields.left _ _)

def countEq (k : Nat) (b : Term n) :
    Proof Δ (.eq (Travel.Birth.count (view k b)) (width k b)) :=
  (mapOne Lists.size (dotsEq k b)).eqTrans ((View.mappedSize _ _ _).eqTrans (Travel.Birth.rangeSize _))

def position (hx : Proof Δ (inBoard k b x)) :
    Proof Δ (Travel.slot (Travel.dots (view k b)) x (atDot k x b)) :=
  (mapTwo Lists.lookup (dotsEq k b) (.refl _)).eqTrans
    ((mappedSlot (reader k) b (Travel.Agreement.rangeSlot hx)).eqTrans (mapOne .succ (readEq _ _ _)))

def boundary (b : Term n) (hx : Proof Δ (slotBound k x)) :
    Proof Δ (.eq (atDot k x b) (fixed x)) :=
  (mapThree .ifZero (ordinaryNone b hx) (.refl _) (.refl _)).eqTrans (zeroBranch _ _)

def ordinary (hit : Proof Δ (Return.ordinary k b x (dot i f t c h))) :
    Proof Δ (.eq (atDot k x b) (label i f t)) := by
  have raw := (mapOne .pred hit).eqTrans (predSucc _)
  have tail := rightField raw
  have out := mapTwo .pairCode (mapOne .succ (mapTwo .pairCode (leftField raw) (leftField tail)))
    (mapTwo .pairCode (leftField (rightField tail)) (.refl (.zero : Term n)))
  exact (mapThree .ifZero hit (.refl _) (.refl _)).eqTrans ((succBranch _ _ _).eqTrans out)

def agree (k : Nat) (u x b y : Term n) := Ledger.related (view k u) x (view k b) y
def good (k : Nat) (b g : Term n) := Color.valid (view k b) g
def coherent (k : Nat) (b : Term n) := good k b (fst (parts b))

def intro (hx : Proof Δ (inBoard k u x)) (hy : Proof Δ (inBoard k b y))
    (eq : Proof Δ (.eq (atDot k x u) (atDot k y b))) :
    Proof Δ (agree k u x b y) :=
  Ledger.coordinates (position hx) (position hy) (mapOne .leftCode eq)
    (mapOne .leftCode (mapOne .rightCode eq))

def equalBirth (hx : Proof Δ (inBoard k u x)) (hy : Proof Δ (inBoard k b y))
    (first : Proof Δ (Return.ordinary k u x (dot i f t c h)))
    (second : Proof Δ (Return.ordinary k b y (dot j l o r s)))
    (same : Proof Δ (agree k u x b y)) :
    Proof Δ (.conj (.eq i j) (.conj (.eq f l) (.eq t o))) := by
  have left := (Inputs.value (position hx)).eqTrans (ordinary first)
  have right := (Inputs.value (position hy)).eqTrans (ordinary second)
  have id := (leftField left).symmEq.eqTrans ((Proof.conjLeft same).eqTrans (leftField right))
  have pairEq := (predSucc _).symmEq.eqTrans ((mapOne .pred id).eqTrans (predSucc _))
  have stamp := (leftField (rightField left)).symmEq.eqTrans
    ((Proof.conjRight same).eqTrans (leftField (rightField right)))
  exact .conjIntro ((pairFields.left _ _).symmEq.eqTrans (leftField pairEq))
    (.conjIntro ((pairFields.right _ _).symmEq.eqTrans (rightField pairEq)) stamp)

end Identity
end Command
end Generate
end History
end Reserve
end Merge
end TimeTravelZF.Inaccessible.Deduction.Permanent
