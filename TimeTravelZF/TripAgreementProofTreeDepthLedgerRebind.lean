import TimeTravelZF.TripAgreementProofTreeDepthColorLegal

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

def Member.rewrite (e : Proof Δ (.eq x y)) (h : Proof Δ (Member.valid labels s i j x)) :
    Proof Δ (Member.valid labels s i j y) := by
  have tail := tailEqOf (tailEqOf e)
  have level := mapOne Lists.size (tailEqOf tail)
  have tag := (headEqOf e).symmEq
  have chain := mapTwo .nodeCode (Proof.refl (.numeral 1)) tail
  refine .conjIntro (.impIntro ?_) (Member.map (.refl _) (.refl _) (.conjRight h) ?_)
  · let A := Formula.eq (flagAt s j) .zero
    have old := Proof.impElim (PRA.under A (Proof.conjLeft h)) assumeEq
    have head := PRA.under A tag
    refine .conjIntro (.impIntro ((PRA.under _ head).eqTrans
      (.impElim (PRA.under _ (.conjLeft old)) assumeEq))) (.impIntro ?_)
    let B := Formula.eq (hd (nameAt labels s j)) (.numeral 3)
    have both := Proof.impElim (PRA.under B (Proof.conjRight old)) assumeEq
    exact .conjIntro ((PRA.under _ head).eqTrans (.conjLeft both))
      (replaceBound (.refl _) (mapOne .succ (PRA.under _ (PRA.under _ level))) (.conjRight both))
  · intro A B p
    exact .conjIntro ((PRA.under A (PRA.under B tag)).eqTrans (.conjLeft p))
      (Subject.change (.refl _) (PRA.under A (PRA.under B chain))
        (PRA.under A (PRA.under B level)) (.conjRight p))

def Member.rebind (board : Proof Δ (Color.coherent s))
    (src : Proof Δ (agrees s i a)) (dst : Proof Δ (agrees s j b))
    (e : Proof Δ (.eq x y)) (h : Proof Δ (Member.valid labels s i j x)) :
    Proof Δ (Member.valid labels s a b y) :=
  Member.rewrite e (Member.subject (.conjLeft (.conjRight src)) (reverse (Color.agree board src))
    (Member.target (Color.agree board dst) h))

def timeBound (pictures : Proof Δ (Color.Picture.all s)) (pos : Proof Δ (validAt (count s) j)) :
    Proof Δ (inRange (fst s) (timeAt s j)) :=
  .conjLeft (Color.Picture.get pictures (Inputs.available pos))

def nameBound (sync : Proof Δ (.eq (size labels) (Support.clock s)))
    (pictures : Proof Δ (Color.Picture.all s)) (pos : Proof Δ (validAt (count s) j)) :
    Proof Δ (inRange labels (timeAt s j)) :=
  replaceBound sync.symmEq (.refl _) (timeBound pictures pos)

def savedBound (sync : Proof Δ (.eq (size labels) (Support.clock s)))
    (boards : Proof Δ (Color.Boards.valid s)) (hit : Proof Δ (Travel.slot (fst s) i u))
    (pos : Proof Δ (validAt (count (view s u)) j)) :
    Proof Δ (inRange labels (timeAt (view s u) j)) :=
  nameBound (sync.eqTrans (mapOne Lists.size (pairFields.left _ _).symmEq))
    (.conjRight (Color.Boards.get (.conjRight boards) hit)) pos

end Ledger
end Depth
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
