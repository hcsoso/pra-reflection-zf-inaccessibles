import TimeTravelZF.BoundaryRowSupply
import TimeTravelZF.TripAgreementProofTreeDepthLedgerSealTracePayload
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

namespace Launch
variable {driver : Program 3}

namespace BankSeed
variable {X W I U V : Term n}

namespace Numerals
variable {M : Term n}

namespace Prefix
variable {P Q Y Z : Term n}

namespace Check
open Travel.Agreement Travel.Agreement.ProofTree.Depth
open Travel.Birth (count boundedEdge diagram)
open Ledger.Seal

/-- The old checker reads flags and ticks at the front of an ordinary
record. Retain every physical slot, including permanent roofs. -/
def project (k : Nat) (x b : Term n) :=
  let raw := Term.binary (Machine.ordinary k) b x
  Term.ternary .ifZero raw (pair .one .zero) (snd (.unary .pred raw))

def reader (k : Nat) : Program 2 := Inputs.Test.term (project k (.var 0) (.var 1))

def entries (k : Nat) (b : Term n) := mapped (reader k) (indices (width k b)) b
def view (k : Nat) (b : Term n) := pair .zero (pair (entries k b) (pair (parts b) .zero))

def readerEq (k : Nat) (x b : Term n) :
    Proof Δ (.eq (.binary (reader k) x b) (project k x b)) := by
  have e : (project k (.var 0) (.var 1)).subst (args x b) = project k x b := by
    simp only [project,pair,snd,Term.subst_ternary,Term.subst_binary,Term.subst_unary,
      Term.subst_zero,Term.subst_one,Term.subst]
    all_goals rfl
  rw [← e]
  exact Inputs.Test.termEq (args x b) _

def dotsEq (k : Nat) (b : Term n) :
    Proof Δ (.eq (Travel.dots (view k b)) (entries k b)) :=
  (mapOne .leftCode (pairFields.right _ _)).eqTrans (pairFields.left _ _)

def graphEq (k : Nat) (b : Term n) :
    Proof Δ (.eq (Travel.Birth.diagram (view k b)) (parts b)) :=
  (mapOne .leftCode ((mapOne .rightCode (pairFields.right _ _)).eqTrans
    (pairFields.right _ _))).eqTrans (pairFields.left _ _)

def countEq (k : Nat) (b : Term n) :
    Proof Δ (.eq (Travel.Birth.count (view k b)) (width k b)) :=
  (mapOne Lists.size (dotsEq k b)).eqTrans ((View.mappedSize _ _ _).eqTrans (Travel.Birth.rangeSize _))

def live (hx : Proof Δ (inBoard k b x)) :
    Proof Δ (Internal.lower (Travel.Birth.count (view k b)) (.unary .succ x)) :=
  replaceBound (countEq _ _).symmEq (.refl _) hx

def edge (hx : Proof Δ (inBoard k b x)) (hy : Proof Δ (inBoard k b y))
    (h : Proof Δ (mem (down b) (pair x y))) :
    Proof Δ (boundedEdge (view k b) x y) :=
  .conjIntro (live hx) (.conjIntro (live hy) (changeMem (mapOne .rightCode (graphEq _ _)) h))

def read (hx : Proof Δ (inBoard k b x)) :
    Proof Δ (.eq (Ledger.point (view k b) x) (project k x b)) :=
  Inputs.value ((mapTwo Lists.lookup (dotsEq k b) (.refl _)).eqTrans
    ((mappedSlot (reader k) b (Travel.Agreement.rangeSlot hx)).eqTrans (mapOne .succ (readerEq _ _ _))))

def permanent (b : Term n) (hx : Proof Δ (slotBound k x)) :
    Proof Δ (.eq (Ledger.flagAt (view k b) x) .one) := by
  have eq := (mapThree .ifZero (ordinaryNone b hx) (.refl (pair .one .zero))
    (.refl (snd (.unary .pred (.binary (Machine.ordinary k) b x))))).eqTrans (zeroBranch _ _)
  exact (mapOne .leftCode ((read (within b hx)).eqTrans eq)).eqTrans (pairFields.left _ _)

def ordinary (hx : Proof Δ (inBoard k b x))
    (hit : Proof Δ (Return.ordinary k b x (dot i f t c h))) :
    Proof Δ (.eq (Ledger.point (view k b) x) (pair f (pair t (pair c h)))) := by
  have raw := (mapOne .pred hit).eqTrans (predSucc _)
  exact (read hx).eqTrans ((mapThree .ifZero hit (.refl _) (rightField raw)).eqTrans
    (succBranch _ _ _))

def tagged (hx : Proof Δ (inBoard k b x))
    (hit : Proof Δ (Return.ordinary k b x (dot i .zero t c h)))
    (slot : Proof Δ (Travel.slot L t r)) :
    Proof Δ (Ledger.tagged L (view k b) x r) := by
  have reading := ordinary hx hit
  exact .conjIntro (leftField reading)
    ((mapTwo Lists.lookup (.refl _) (leftField (rightField reading))).eqTrans slot)

def linkTag (ok : Proof Δ (link k P b L u v (dot i .zero t c h) t r q)) :
    Proof Δ (Ledger.tagged L (view k b) v r) := by
  have records := Proof.conjRight (Proof.conjRight (Proof.conjRight ok))
  exact tagged (.conjLeft (.conjRight ok)) (.conjLeft records) (.conjLeft (.conjRight records))

def linkEdge (ok : Proof Δ (link k P b L u v a t r q)) :
    Proof Δ (boundedEdge (view k b) u v) :=
  edge (.conjLeft ok) (.conjLeft (.conjRight ok)) (.conjLeft (.conjRight (.conjRight ok)))

end Check
end Prefix
end Numerals
end BankSeed
end Launch
end Command
end Generate
end History
end Reserve
end Merge
end TimeTravelZF.Inaccessible.Deduction.Permanent
