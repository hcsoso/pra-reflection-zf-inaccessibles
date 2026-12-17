import TimeTravelZF.TripAgreementProofTreeDepthLedgerSealRegularEmit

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

namespace Seal.Regular
open TriggerDraw

def retained (s t i a : Term n) :=
  Formula.conj (.imp (Travel.slot (dots s) i a) (Travel.slot (dots t) i a))
    (.imp (Travel.slot (fst s) i a) (Travel.slot (fst t) i a))

def slotsAt (N g s x i a k : Term n) :=
  Formula.imp (tracked N g s x) (.imp (Internal.lower (amount s) (.unary .succ k))
    (retained s (stage N s x k) i a))

def changeBoard (e : Proof Δ (.eq u t)) (old : Proof Δ (retained s t i a)) :
    Proof Δ (retained s u i a) := by
  have ds := mapOne .leftCode (mapOne .rightCode e)
  have ps := mapOne .leftCode e
  exact .conjIntro
    (.impIntro ((mapTwo Lists.lookup (PRA.under _ ds) (.refl _)).eqTrans
      (.impElim (PRA.under _ (.conjLeft old)) assumeEq)))
    (.impIntro ((mapTwo Lists.lookup (PRA.under _ ps) (.refl _)).eqTrans
      (.impElim (PRA.under _ (.conjRight old)) assumeEq)))

def slotsStart (N g s x i a : Term n) :
    Proof Δ (slotsAt N g s x i a .zero) :=
  .impIntro (.impIntro (changeBoard ((mapOne .pred (nilRun N s x)).eqTrans (predSucc _))
    (.conjIntro (.impIntro assumeEq) (.impIntro assumeEq))))

def slotsStep (old : Proof Δ (slotsAt N g s x i a k)) :
    Proof Δ (slotsAt N g s x i a (.unary .succ k)) := by
  let P := tracked N g s x
  let B := Internal.lower (amount s) (.unary .succ (.unary .succ k))
  have st := PRA.under B (branchAssumption (Δ := Δ) P)
  have cap := withinPrev (branchAssumption (Δ := P :: Δ) B)
  have h := Proof.impElim (Proof.impElim (run N g s x k) st) cap
  have prior := Proof.impElim (Proof.impElim (PRA.under B (PRA.under P old)) st) cap
  have room := enough (branchAssumption B) (Proof.conjLeft (Proof.conjRight (Proof.conjRight h)))
  have can := ready (Proof.conjLeft (Proof.conjRight h)) room
  have next := nextRun (Proof.conjLeft h) can
  exact .impIntro (.impIntro (changeBoard ((mapOne .pred next).eqTrans (predSucc _))
    (.conjIntro (.impIntro (Birth.outputSlot _ _ _ (.impElim (PRA.under _ (.conjLeft prior)) assumeEq)))
      (.impIntro (Birth.outputPage _ _ _ (.impElim (PRA.under _ (.conjRight prior)) assumeEq))))))

end Seal.Regular
end Ledger
end Depth
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
