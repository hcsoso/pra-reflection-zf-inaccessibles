import TimeTravelZF.BoundaryReserveState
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

def postWidth (k : Nat) (v b q : Term n) :
    Proof Δ (.eq (width k (joined k v b q)) (width k (output k v b q))) := by
  have dots := (mapOne .leftCode (joinEq (Δ := Δ) k v b q)).eqTrans (pairFields.left _ _)
  exact (widthEq _ _).eqTrans ((mapTwo .add (.refl _) (mapOne Lists.size
    (dots.eqTrans (boardDots _ _ _ _).symmEq))).eqTrans (widthEq _ _).symmEq)

def moved (v q : Term n) (hx : Proof Δ (inBoard k b x)) :
    Proof Δ (inBoard k (output k v b q) (image k v x)) :=
  replaceBound (postWidth _ _ _ _) (.refl _) (rightBound v q hx)

def stayed (v q : Term n) (hx : Proof Δ (inBoard k b x)) :
    Proof Δ (inBoard k (output k b v q) x) :=
  replaceBound (postWidth _ _ _ _) (.refl _) (leftBound v q hx)

def after (N p d g m r : Term n) (hx : Proof Δ (inBoard k b x)) :
    Proof Δ (inBoard k (afterBirth k N p b d (tag g m r)) x) :=
  replaceBound (widthAfter _ _ _ _ _ _ _ _).symmEq (.refl _) (withinNext hx)

def birth (d g m r : Term n) (old : Data Δ k N h u i E F p b j z c C D l f L) :
    Data Δ k N h u i E F (savedPage p b) (afterBirth k N p b d (tag g m r)) j z c C D l f L where
  past := Travel.Birth.old (cell b .zero) old.past
  mark := changeMem (marksAfter _ _ _ _ _ _ _ _) (catLeft _ old.mark)
  key := Return.old _ _ _ _ _ _ old.key
  marker := Return.old _ _ _ _ _ _ old.marker
  seen := old.seen
  domain := old.domain
  graph := old.graph
  hj := after _ _ _ _ _ _ old.hj
  hl := after _ _ _ _ _ _ old.hl
  hf := after _ _ _ _ _ _ old.hf
  selfLink := Return.selfAfter _ _ _ _ _ _ old.hj
  credit := old.credit

/-- A saved page can be used on the left with the current archive.
Only its original timestamp lookup is needed in that archive. -/
def restore (v q : Term n) (old : Data Δ k N h u i E F p b j z c C D l f L) :
    Data Δ k N h u i E F p (output k b v q) j z c C D l f L where
  past := old.past
  mark := by
    have read : Proof Δ (.eq (companions (output k b v q)) (stamps k b v q)) :=
      (mapOne .leftCode ((mapOne .rightCode ((mapOne .rightCode (outputEq _ _ _ _)).eqTrans
        (pairFields.right _ _))).eqTrans (pairFields.right _ _))).eqTrans (pairFields.left _ _)
    exact changeMem (read.eqTrans (stampEq _ _ _ _)) (catLeft _ old.mark)
  key := leftOrdinary v q old.key
  marker := leftOrdinary v q old.marker
  seen := old.seen
  domain := old.domain
  graph := old.graph
  hj := stayed v q old.hj
  hl := stayed v q old.hl
  hf := stayed v q old.hf
  selfLink := changeMem (mapOne .leftCode (diagramEq _ _ _ _))
    (changeMem (mapOne .leftCode (Permanent.closeEq _ _ _ _))
      (reflexive _ _ (leftBound v q old.hj)))
  credit := old.credit

def advancePage (v : Term n) (old : Data Δ k N h u i E F p b j z c C D l f L) :
    Data Δ k N h u i E F (savedPage p v) b j z c C D l f L :=
  { old with past := Travel.Birth.old (cell v .zero) old.past }

def shift (v : Term n) (old : Data Δ k N h u i E F p b j z c C D l f L)
    (cut : Proof Δ (Internal.lower (cap q) H)) (le : Proof Δ (Internal.lower L H)) :
    Data Δ k N h u i E F p (output k v b q) (image k v j) (image k v z)
      (remaining c q) (translated k v C) (translated k v D) (image k v l) (image k v f) H where
  past := old.past
  mark := copyMark k v q old.mark
  key := copy v q old.key
  marker := copy v q old.marker
  seen := savedSlot k v old.seen
  domain := savedSlot k v old.domain
  graph := savedSlot k v old.graph
  hj := moved v q old.hj
  hl := moved v q old.hl
  hf := moved v q old.hf
  selfLink := copySelf v q old.hj
  credit := floor (extendBound old.credit le) cut

end Reserve
end Merge
end TimeTravelZF.Inaccessible.Deduction.Permanent
