import TimeTravelZF.TripAgreementTripleReturn
import TimeTravelZF.TripAgreementProofTreeDepthLedgerSealPlanConnect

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
namespace Seal.LeftPlan
open ObjectWalk

def chain (closed : Proof Δ (Floyd.boardClosed s)) (A : Proof Δ (agrees s i j))
    (B : Proof Δ (agrees s j l)) : Proof Δ (agrees s i l) := by
  have fwd := Floyd.sameTrans closed (Physical.forward A) (Physical.forward B)
  have rev := Floyd.sameTrans closed (Physical.backward B) (Physical.backward A)
  exact .conjIntro (.conjLeft fwd) (.conjIntro (.conjLeft (.conjRight fwd))
    (.conjIntro (.conjRight (.conjRight fwd)) (.conjRight (.conjRight rev))))

def composeSlot (closed : Proof Δ (Floyd.boardClosed s))
    (A : Proof Δ (Occurrence.matchesAt s d x y i j)) (B : Proof Δ (Occurrence.matchesAt s d w y l j)) :
    Proof Δ (Occurrence.matchesAt s d x w i l) := by
  let P := Internal.lower i d
  have left := Proof.impElim (.conjRight (PRA.under P A)) assumeEq
  have right := Proof.impElim (.conjRight (PRA.under P (Occurrence.flip B))) (.conjLeft left)
  exact .conjIntro (.impIntro (ObjectWalk.Triple.bound (PRA.under _ A) (PRA.under _ B) assumeEq))
    (.impIntro (.conjIntro (.conjLeft right)
      (chain (PRA.under P closed) (.conjRight left) (.conjRight right))))

def rule (f h s a d u v k z x w y : Term n) :
    let t := result s a d u v k z
    ObjectWalk.Triple.Rule (ObjectWalk.world f t x y) (ObjectWalk.world h t w y) (ObjectWalk.world f t x y) (ObjectWalk.world h t w y)
      (ObjectWalk.world f t x w) (.eq .zero .zero) where
  apply := by
    intro Γ r p i j l _ dep A B _ _
    have e := ObjectWalk.Triple.sameDepth _ _ _ _ _ _ _ _ dep
    let t := result s a d u v k z
    exact (ObjectWalk.Joint.context _ _ _ _ r).give (composeSlot (Floyd.tripClosed _ _ _ _ _ _ _)
      ((ObjectWalk.Joint.context f t x y r).take A)
      (changeContext (.refl _) e.symmEq (.refl _) (.refl _)
        ((ObjectWalk.Joint.context h t w y p).take B)))

def compose (A : Proof Δ (ObjectWalk.Joint.valid f g (result s a d u v k z) x y))
    (B : Proof Δ (ObjectWalk.Joint.valid h g (result s a d u v k z) w y)) :
    Proof Δ (ObjectWalk.Joint.valid f h (result s a d u v k z) x w) := by
  have L := Proof.conjLeft A
  have R := Proof.conjLeft B
  refine .conjIntro ?_ (ObjectWalk.Triple.combineScope (.conjRight A) (.conjRight B))
  refine ObjectWalk.Triple.applyWith (E := .eq .zero .zero) (.refl _) ?_ (ObjectWalk.Triple.root L R L R)
  simp only [ObjectWalk.Joint.riseWorld,Cert.riseResult,Formula.weaken,Formula.rename,Term.rename_zero]
  exact rule _ _ _ _ _ _ _ _ _ _ _ _

end Seal.LeftPlan
end Ledger
end Depth
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
