import TimeTravelZF.BoundaryCommandPair
import TimeTravelZF.BoundaryRegularReturn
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

namespace ChoiceBatch
variable {driver : Program 3}

variable {V X Y Z P T : Term n}

/-- The pivot stays on the original page. Only the current endpoints,
credit and histories move on the right of a paste. -/
structure Link (Δ : List (Formula n)) (k : Nat) (N p b x z u j i A B c C D : Term n) where
  marked : Proof Δ (mem (companions b) (pair x z))
  key : Proof Δ (Return.ordinary k b x (dot i .one A c C))
  marker : Proof Δ (Return.ordinary k b z (dot i .one B c D))
  past : Proof Δ (slot p B u)
  pivot : Proof Δ (Return.ordinary k u j (dot i .one A N (indices j)))
  seen : Proof Δ (slot D j x)
  bound : Proof Δ (inBoard k b x)
  selfLink : Proof Δ (Return.same b x x)

def linked (k : Nat) (N p b x z u j i A B c C D : Term n) :=
  Formula.conj (mem (companions b) (pair x z))
    (.conj (Return.ordinary k b x (dot i .one A c C))
    (.conj (Return.ordinary k b z (dot i .one B c D))
    (.conj (slot p B u)
    (.conj (Return.ordinary k u j (dot i .one A N (indices j)))
    (.conj (slot D j x) (.conj (inBoard k b x) (Return.same b x x)))))))

namespace Link
variable (old : Link Δ k N p b x z u j i A B c C D)
include old

def give : Proof Δ (linked k N p b x z u j i A B c C D) :=
  .conjIntro old.marked (.conjIntro old.key (.conjIntro old.marker (.conjIntro old.past
    (.conjIntro old.pivot (.conjIntro old.seen (.conjIntro old.bound old.selfLink))))))

def guards (pos : Proof Δ (nonzeroTerm c)) :
    Return.Guards Δ k N p b x z z j (dot i .one A c C) (dot i .one B c D)
      u (dot i .one A N (indices j)) x where
  companion := old.marked
  key := old.key
  marker := old.marker
  roof := Reserve.flag _ _ _ _
  past := (mapTwo Lists.lookup (.refl _) (Reserve.stamp _ _ _ _)).eqTrans old.past
  pivot := old.pivot
  image := Reserve.entry _ _ _ old.seen
  positive := liveEq (Reserve.amount _ _ _ _).symmEq pos
  full := Reserve.amount _ _ _ _
  identified := old.selfLink
  time := (Reserve.stamp _ _ _ _).eqTrans (Reserve.stamp _ _ _ _).symmEq

def change (log : Proof Δ (.eq S p)) (eq : Proof Δ (.eq t b)) :
    Link Δ k N S t x z u j i A B c C D where
  marked := changeMem (mapOne .leftCode (mapOne .rightCode (mapOne .rightCode eq))) old.marked
  key := (mapTwo (Machine.ordinary k) eq (.refl _)).eqTrans old.key
  marker := (mapTwo (Machine.ordinary k) eq (.refl _)).eqTrans old.marker
  past := (mapTwo Lists.lookup log (.refl _)).eqTrans old.past
  pivot := old.pivot
  seen := old.seen
  bound := replaceBound (mapOne (Machine.width k) eq).symmEq (.refl _) old.bound
  selfLink := changeMem (mapOne .leftCode (mapOne .leftCode (mapOne .rightCode eq))) old.selfLink

def appendPage (v : Term n) : Link Δ k N (savedPage p v) b x z u j i A B c C D :=
  { old with past := Travel.Birth.old (cell v .zero) old.past }

def add (d g m r : Term n) :
    Link Δ k N (savedPage p b) (afterBirth k N p b d (tag g m r)) x z u j i A B c C D where
  marked := changeMem (marksAfter _ _ _ _ _ _ _ _) (catLeft _ old.marked)
  key := Return.old _ _ _ _ _ _ old.key
  marker := Return.old _ _ _ _ _ _ old.marker
  past := Travel.Birth.old (cell b .zero) old.past
  pivot := old.pivot
  seen := old.seen
  bound := Reserve.after _ _ _ _ _ _ old.bound
  selfLink := Return.selfAfter _ _ _ _ _ _ old.bound

def copyRight (v q : Term n) :
    Link Δ k N p (output k v b q) (image k v x) (image k v z) u j i A B (remaining c q)
      (translated k v C) (translated k v D) where
  marked := copyMark k v q old.marked
  key := Reserve.copy v q old.key
  marker := Reserve.copy v q old.marker
  past := old.past
  pivot := old.pivot
  seen := savedSlot k v old.seen
  bound := moved v q old.bound
  selfLink := copySelf v q old.bound

def stayLeft (v q : Term n) : Link Δ k N p (output k b v q) x z u j i A B c C D where
  marked := by
    have read : Proof Δ (.eq (companions (output k b v q)) (stamps k b v q)) :=
      (mapOne .leftCode ((mapOne .rightCode ((mapOne .rightCode (outputEq _ _ _ _)).eqTrans
        (pairFields.right _ _))).eqTrans (pairFields.right _ _))).eqTrans (pairFields.left _ _)
    exact changeMem (read.eqTrans (stampEq _ _ _ _)) (catLeft _ old.marked)
  key := leftOrdinary v q old.key
  marker := leftOrdinary v q old.marker
  past := old.past
  pivot := old.pivot
  seen := old.seen
  bound := stayed v q old.bound
  selfLink := changeMem (mapOne .leftCode (diagramEq _ _ _ _))
    (changeMem (mapOne .leftCode (Permanent.closeEq _ _ _ _))
      (reflexive _ _ (leftBound v q old.bound)))

end Link

def unpack (ok : Proof Δ (linked k N p b x z u j i A B c C D)) :
    Link Δ k N p b x z u j i A B c C D := by
  have h1 := Proof.conjRight ok
  have h2 := Proof.conjRight h1
  have h3 := Proof.conjRight h2
  have h4 := Proof.conjRight h3
  have h5 := Proof.conjRight h4
  have h6 := Proof.conjRight h5
  exact ⟨.conjLeft ok,.conjLeft h1,.conjLeft h2,.conjLeft h3,.conjLeft h4,.conjLeft h5,
    .conjLeft h6,.conjRight h6⟩

end ChoiceBatch
end Command
end Generate
end History
end Reserve
end Merge
end TimeTravelZF.Inaccessible.Deduction.Permanent
