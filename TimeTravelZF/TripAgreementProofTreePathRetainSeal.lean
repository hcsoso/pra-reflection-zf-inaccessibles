import TimeTravelZF.TripAgreementProofTreePathRetainLedger

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}

namespace TreeScan.Travel.Agreement
open Script.Scan Grid Birth Anchor
variable {s N g h x y t a b c d i j r u v z k m p l w f q : Term n}

namespace ProofTree
open Inputs Inputs.Archive Inputs.Archive.Links
open Cert (header pointer details)
open Track.Batch (baseAt testAt)
open Annotation (consEq)
variable {log : Term n}
namespace Path
open PairRange

namespace Retain

open RebuildRows
variable {key H out : Term n} {rev : Bool} {op : Program 2}

namespace Check
open Depth Depth.Ledger Annotation
variable {labels tape bound : Term n}

open Seal

def geometryEntry (dir : Proof Δ (direction rev op k t v f y g))
    (old : Proof Δ (Geometry.entry labels s y g x)) :
    Proof Δ (Geometry.entry labels s v f x) := by
  have tag := Direction.tagAt dir
  refine .conjIntro (.impIntro ?_) (.conjIntro (.impIntro ?_) (.impIntro ?_))
  · let P := Formula.eq (hd f) .one
    have e := Direction.pairPoints (idx := 1) (PRA.under P dir) (by decide) assumeEq
    exact Geometry.change (.conjLeft e) (.conjRight e) (.refl _)
      (.impElim (PRA.under P (.conjLeft old)) ((PRA.under P tag).eqTrans assumeEq))
  · let P := Formula.eq (hd f) (.numeral 4)
    have e := Direction.single (idx := 4) (PRA.under P dir) (by decide) (by decide) assumeEq
    exact TriggerDraw.shiftEdge (.refl _) e
      (.impElim (PRA.under P (.conjLeft (.conjRight old))) ((PRA.under P tag).eqTrans assumeEq))
  · let P := Formula.eq (hd f) (.numeral 5)
    have e := Direction.rowPoint (PRA.under P dir) assumeEq
    exact TraceOrder.reindex (.refl _) e
      (.impElim (PRA.under P (.conjRight (.conjRight old))) ((PRA.under P tag).eqTrans assumeEq))

def sealEntry (dir : Proof Δ (direction rev op k t v f y g))
    (old : Proof Δ (Seal.entry labels tape bound s y g x)) :
    Proof Δ (Seal.entry labels tape bound s v f x) := by
  let P := Formula.eq (hd f) .one
  refine .impIntro ?_
  have e := Direction.pairPoints (idx := 1) (PRA.under P dir) (by decide) assumeEq
  have pt := mapTwo getDefault (Proof.refl (dots s)) (Proof.conjRight e)
  have flag := mapOne .leftCode pt
  have name := mapTwo getDefault (Proof.refl labels) (mapOne .leftCode (mapOne .rightCode pt))
  have tag := (PRA.under P (Direction.tagAt dir)).eqTrans assumeEq
  refine Seal.mapAt flag name (.impElim (PRA.under P old) tag) ?_
  intro A B data
  exact Seal.reindex (PRA.under A (PRA.under B (Proof.conjLeft e)))
    (PRA.under A (PRA.under B (Proof.conjRight e))) (.refl _) data

def geometry : Check := ⟨Geometry.step,.labels⟩
def sealCheck : Check := ⟨Seal.Tree.step,.seal⟩

def geometryProof : Preserved geometry where
  read tree chk := .conjRight (Geometry.read tree chk)
  make dir tree chk kids :=
    Geometry.make _ _ (.conjIntro (geometryEntry dir (.conjLeft (Geometry.read tree chk))) kids)

def regroup (key s c : Term n) :
    Proof Δ (.eq (Seal.Tree.value (fst (fst key)) (snd (fst key)) (snd key) s c)
      (.binary (paramCourse sealCheck.step) c (sealCheck.params key s))) :=
  mapTwo (paramCourse Seal.Tree.step) (.refl _) (mapTwo .pairCode (allPairs (fst key)) (.refl _))

def sealProof : Preserved sealCheck where
  read := by
    intro n Γ N p s log y g x c key tree chk
    have raw := Proof.conjRight (Seal.Tree.read tree ((regroup key s c).eqTrans chk))
    have l := (regroup (Δ := Γ) key s (lhs c)).symmEq
    have r := (regroup (Δ := Γ) key s (rhs c)).symmEq
    refine .conjIntro (.impIntro ?_) (.conjIntro (.impIntro ?_) (.impIntro ?_))
    · have h := Proof.impElim (PRA.under (.eq (hd g) (.numeral 9)) (.conjLeft raw)) assumeEq
      exact .conjIntro ((PRA.under _ l).eqTrans (.conjLeft h)) ((PRA.under _ r).eqTrans (.conjRight h))
    · exact (PRA.under _ l).eqTrans (.impElim (PRA.under _ (.conjLeft (.conjRight raw))) assumeEq)
    · exact (PRA.under _ l).eqTrans (.impElim (PRA.under _ (.conjRight (.conjRight raw))) assumeEq)
  make := by
    intro n Γ rev op N p s log y g x c key k t v f a b dir tree chk kids
    have h := Proof.conjLeft (Seal.Tree.read tree ((regroup key s c).eqTrans chk))
    have l := regroup (Δ := Γ) key s a
    have r := regroup (Δ := Γ) key s b
    refine (regroup _ _ _).symmEq.eqTrans (Seal.Tree.make _ _ (.conjIntro (sealEntry dir h)
      (.conjIntro (.impIntro ?_) (.conjIntro (.impIntro ?_) (.impIntro ?_)))))
    · have both := Proof.impElim (PRA.under (.eq (hd f) (.numeral 9)) (.conjLeft kids)) assumeEq
      exact .conjIntro ((PRA.under _ l).eqTrans (.conjLeft both)) ((PRA.under _ r).eqTrans (.conjRight both))
    · exact (PRA.under _ l).eqTrans (.impElim (PRA.under _ (.conjLeft (.conjRight kids))) assumeEq)
    · exact (PRA.under _ l).eqTrans (.impElim (PRA.under _ (.conjRight (.conjRight kids))) assumeEq)

def sealAt (labels tape bound s c : Term n) :
    Proof Δ (.eq (.binary (paramCourse sealCheck.step) c (sealCheck.params (pair (pair labels tape) bound) s))
      (Seal.Tree.value labels tape bound s c)) :=
  mapTwo (paramCourse Seal.Tree.step) (.refl _) (mapTwo .pairCode (pairFields.left _ _)
    (mapTwo .pairCode (pairFields.right _ _) (.refl _)))

def preserveSeal (dir : Proof Δ (direction rev op k t v f y g))
    (old : Proof Δ (valid N p s log y g x c)) (chk : Proof Δ (Seal.Tree.ok labels tape bound s c)) :
    Proof Δ (Seal.Tree.ok labels tape bound s (rebuild k v f x c t y g)) :=
  (sealAt labels tape bound s _).symmEq.eqTrans
    (AuxCheck.preserve (key := pair (pair labels tape) bound) sealProof dir old
      ((sealAt labels tape bound s c).eqTrans chk))

end Check

end Retain
end Path
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
