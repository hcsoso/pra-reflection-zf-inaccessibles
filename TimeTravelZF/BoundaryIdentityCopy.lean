import TimeTravelZF.BoundaryIdentityClosure
import TimeTravelZF.TripAgreementProofTreeDepthColorTrip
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

def projected (a : Term n) := label (fst a) (fst (snd a)) (fst (snd (snd a)))

def carry (k : Nat) (a p : Term n) :
    Proof Δ (.eq (projected (.binary (Machine.Trip.carry k) a p)) (projected a)) := by
  let ys := args a p
  have src : Proof Δ (.eq (.app (.proj 0) ys) a) := .equation (.proj 0 ys)
  have rest := unaryComp .rightCode _ ys src
  have tail := unaryComp .rightCode _ ys rest
  let info := rightCode.apply₁ (rightCode.apply₁ (rightCode.apply₁ (.proj 0 : Program 2)))
  let cost := leftCode.apply₁ info
  let cap := rightCode.apply₁ (.proj 1 : Program 2)
  let hist := (Machine.Trip.slots k).apply₂ (rightCode.apply₁ info) (leftCode.apply₁ (.proj 1))
  let extra := pairCode.apply₂ (ifLt cost cap cost cap) hist
  have val := binaryComp .pairCode _ extra ys (unaryComp .leftCode _ ys tail) (.refl _)
  have row := binaryComp .pairCode _ _ ys (unaryComp .leftCode _ ys rest) val
  have eq := binaryComp .pairCode _ _ ys (unaryComp .leftCode _ ys src) row
  exact mapTwo .pairCode (mapOne .succ (mapTwo .pairCode (leftField eq) (leftField (rightField eq))))
    (mapTwo .pairCode (leftField (rightField (rightField eq))) (.refl _))

def shiftedEq (k : Nat) (x y b : Term n) (eq : Proof Δ (.eq x y)) :
    Proof Δ (.eq (atDot k x b) (atDot k y b)) :=
  (readEq k x b).symmEq.eqTrans ((mapTwo (reader k) eq (.refl _)).eqTrans (readEq _ _ _))

def copied (u q : Term n) (hx : Proof Δ (inBoard k b x)) :
    Proof Δ (.eq (atDot k x b) (atDot k (image k u x) (output k u b q))) := by
  refine casesOf (P := Internal.lower x (.numeral k)) (Q := upper x (.numeral k))
    (Internal.compare x (.numeral k)) ?_ ?_
  · have le : Proof (Internal.lower x (.numeral k) :: Δ) (Internal.lower x (.numeral k)) := assumeEq
    have hit := actualSlot (PRA.under _ hx) le
    exact (raw hit).eqTrans (((raw (rightOrdinary u q hit)).eqTrans (carry _ _ _)).symmEq)
  · have lt : Proof (upper x (.numeral k) :: Δ) (slotBound k x) := PairRange.strictBound assumeEq
    exact (boundary b lt).eqTrans ((boundary _ lt).symmEq.eqTrans
      (shiftedEq k _ _ _ (pinned (count u) lt).symmEq))

def len (k : Nat) (u b q : Term n) :
    Proof Δ (.eq (width k (output k u b q)) (width k (joined k u b q))) :=
  (Regularity.landed (Proof.refl (output k u b q))).widthEq

def onLeft (b q : Term n) (hx : Proof Δ (inBoard k u x)) :
    Proof Δ (inBoard k (output k u b q) x) :=
  replaceBound (len _ _ _ _).symmEq (.refl _) (leftBound b q hx)

def onRight (u q : Term n) (hx : Proof Δ (inBoard k b x)) :
    Proof Δ (inBoard k (output k u b q) (image k u x)) :=
  replaceBound (len _ _ _ _).symmEq (.refl _) (rightBound u q hx)

def link (k : Nat) (u b x y : Term n) :=
  Formula.conj (inBoard k u x) (.conj (inBoard k b y) (agree k u x b y))

def cross (q : Term n) (h : Proof Δ (link k u b x y)) :
    Proof Δ (Color.endpoints (view k (output k u b q)) x (image k u y)) := by
  have l := Proof.conjLeft h
  have r := Proof.conjLeft (.conjRight h)
  have L := onLeft b q l
  have R := onRight u q r
  have eq := intro l L (keep l (leftOrdinary b q))
  exact .conjIntro (replaceBound (countEq _ _).symmEq (.refl _) L)
    (.conjIntro (replaceBound (countEq _ _).symmEq (.refl _) R)
      (Ledger.transitive (Ledger.reverse eq)
        (Ledger.transitive (.conjRight (.conjRight h)) (intro r R (copied u q r)))))

def oldEdges (u q : Term n) (ok : Proof Δ (coherent k b)) :
    Proof Δ (good k (output k u b q) (.binary (Machine.Trip.shifted k true) (fst (parts b)) (count u))) := by
  refine Color.build ?_
  intro P i j hit
  have src := Color.unmap (Machine.Trip.edge k true) (fst (parts b)) (count u) hit
  have ends := Color.read (PRA.under P ok) (Color.slotMem (Inputs.available (.conjLeft src)))
  have l := replaceBound (countEq _ _) (.refl _) (.conjLeft ends)
  have r := replaceBound (countEq _ _) (.refl _) (.conjLeft (.conjRight ends))
  have L := onRight u q l
  have R := onRight u q r
  have eq := (Proof.conjRight src).eqTrans
    ((mapTwo (Machine.Trip.edge k true) (PairRange.allPairs _).symmEq (.refl _)).eqTrans (shiftBoth _ _ _ _))
  exact Color.project eq (.conjIntro (replaceBound (countEq _ _).symmEq (.refl _) L)
    (.conjIntro (replaceBound (countEq _ _).symmEq (.refl _) R)
      (Ledger.transitive (Ledger.reverse (intro l L (copied u q l)))
        (Ledger.transitive (.conjRight (.conjRight ends)) (intro r R (copied u q r))))))

end Identity
end Command
end Generate
end History
end Reserve
end Merge
end TimeTravelZF.Inaccessible.Deduction.Permanent
