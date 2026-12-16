import TimeTravelZF.TripAgreementProofTreeDepthLedgerTriggerSites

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
namespace Depth
open Library
open Reindex Lowering Placement Funding
open Cert.Vault.Special
variable {ctx xs ann refs stack trees ms cs pc : Term n} {R : Formula n}
open Exit Annotation
variable {driver : Program 4} {gate : Program 1}
open Track.Batch

open Inputs (pick)
open Library.Encode Source.Quote
variable {idx o m : Nat} {path : List Bool} {Γ : Ctx}
namespace Ledger
variable {labels next flag mark : Term n}

namespace TriggerDraw
open Support (clock)
open Support.Check.Origin (stampAt insertionTape collectionTape leftHole rightHole colHole)

/-- The right endpoint must actually be above the base in this board.
Its birth stamp alone cannot authorize the draw. -/
structure Above (Δ : List (Formula n)) (s x i a : Term n) where
  edge : Proof Δ (boundedEdge s x i)
  top : Proof Δ (Travel.slot (dots s) i a)
  roof : Proof Δ (.eq (fst a) .one)

def fromTrack (h : Proof Δ (Anchor.track s g)) :
    let x := Anchor.index s g
    Above Δ s x (.unary .succ x) (Anchor.point s (.unary .succ x)) :=
  ⟨.conjLeft (.conjRight h),.conjLeft (.conjRight (.conjRight h)),.conjRight (.conjRight (.conjRight h))⟩

def fromOrder (edge : Proof Δ (boundedEdge s x i)) (top : Proof Δ (Facts.ceiling s i)) :
    Above Δ s x i (point s i) :=
  ⟨edge, Inputs.available (.conjLeft top), .conjRight top⟩

def Above.keep (h : Above Δ s x i a) (N y k : Term n) : Above Δ (output N s y k) x i a :=
  ⟨Birth.stable _ _ _ h.edge,Birth.outputSlot _ _ _ h.top,h.roof⟩

def Above.ready (h : Above Δ s x i a) (room : Proof Δ (Reindex.room s)) : DrawReady Δ s x :=
  Birth.fromEdge (Inputs.available (.conjLeft h.edge)) h.top h.roof
    (.conjRight (.conjRight h.edge)) (positiveOf (withinPrev room))
    (.impIntro (.absurd (.impElim (PRA.under _ (Birth.notLast room)) assumeEq)))

def remaining (N x k : Term n) (room : Proof Δ (Reindex.room s))
    (bound : Proof Δ (Internal.lower (amount s) (.unary .succ b))) :
    Proof Δ (Internal.lower (amount (output N s x k)) b) := by
  have eq := (mapOne .leftCode (Birth.decrement N x k (Birth.notLast room))).eqTrans
    (pairFields.left _ _)
  exact replaceBound eq.symmEq (.refl _) (Birth.predLower bound)

def twice (x : Term n) := Birth.action x (.numeral 2)
def insertMoves (x y g : Term n) := push (twice y) (push (twice y) (push (twice x) g))
def collectMoves (x g : Term n) := push (twice x) (push (Birth.action x (.numeral 4)) g)
def inserted (N s x y : Term n) := post N (post N (post N s x .zero) y .zero) y .zero
def collected (N s x : Term n) := post N (output N s x (.numeral 4)) x .zero

def playInsert (start : Proof Δ (Anchor.valid N g s)) (first : Above Δ s x i a)
    (room : Proof Δ (Internal.lower (amount s) (.numeral 4))) :
    let y := Anchor.index s g
    Multi.Played Δ N g s (insertMoves x y .zero) (insertMoves x y g) (inserted N s x y) := by
  let y := Anchor.index s g
  have pin := withinPrev (withinPrev room)
  have one := (Multi.empty start).draw (first.ready pin) (Proof.succNotZero .one)
  have bound := remaining N x (.numeral 2) pin room
  have base := (fromTrack (Proof.conjRight start)).keep N x (.numeral 2)
  have two := one.draw (base.ready (withinPrev bound)) (Proof.succNotZero .one)
  have last := remaining N y (.numeral 2) (withinPrev bound) bound
  exact two.draw ((base.keep N y (.numeral 2)).ready last) (.succNotZero .one)

def playCollect (start : Proof Δ (Anchor.valid N g s))
    (room : Proof Δ (Internal.lower (amount s) (.numeral 3))) :
    let x := Anchor.index s g
    Multi.Played Δ N g s (collectMoves x .zero) (collectMoves x g) (collected N s x) := by
  let x := Anchor.index s g
  have base := fromTrack (Proof.conjRight start)
  have first := (Multi.empty start).draw (base.ready (withinPrev room)) (Proof.succNotZero (.numeral 3))
  exact first.draw ((base.keep N x (.numeral 4)).ready
    (remaining N x (.numeral 4) (withinPrev room) room)) (.succNotZero .one)

end TriggerDraw

end Ledger
end Depth
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
