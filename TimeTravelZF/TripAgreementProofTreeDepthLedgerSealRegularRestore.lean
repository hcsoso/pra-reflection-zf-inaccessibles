import TimeTravelZF.TripAgreementProofTreeDepthLedgerSealRegularAccess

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

open Annotation (origin keyData markData keyDot markDot)

def key (u v y : Term n) :=
  Formula.eq (snd (snd u)) (pair (.unary .pred (credit v)) (.unary .succ y))

def recover (s' : Term n)
    (live : Proof Δ (Denials.live N s (keyDot t) (markDot t) (origin t) (keyData t) (markData t)
      (Annotation.page t) (Annotation.pivot t) f))
    (savedKey : Proof Δ (key (Annotation.page t) (Annotation.pivot t) y)) :
    Proof Δ (.conj (.eq (amount (Mixed.boardFor s' t)) (.unary .pred N))
      (.eq (pin (Mixed.boardFor s' t)) (.unary .succ y))) := by
  have full := (Denials.unpack (Proof.conjLeft live)).full
  have eq := (Exit.restoredControls (Δ := Δ) s' (keyData t) (markData t) (Annotation.page t)
    (Annotation.pivot t) (origin t) (markDot t)).eqTrans
      (savedKey.eqTrans (mapTwo .pairCode (mapOne .pred full) (.refl _)))
  exact .conjIntro ((mapOne .leftCode eq).eqTrans (pairFields.left _ _))
    ((mapOne .rightCode eq).eqTrans (pairFields.right _ _))

def replay {s' f' t' : Term n}
    (old : Synced Δ driver p i g (Mixed.boardFor s' t) (LeftPlan.control w x xs))
    (live : Proof Δ (Denials.live ((source driver).budget p) s (keyDot t) (markDot t) (origin t)
      (keyData t) (markData t) (Annotation.page t) (Annotation.pivot t) f))
    (savedKey : Proof Δ (key (Annotation.page t) (Annotation.pivot t) y))
    (kind : Proof Δ (.eq (fst w) .one))
    (edge : Proof Δ (boundedEdge (Mixed.boardFor s' t) (lhs x) y))
    (ticket : Proof Δ (Mixed.ticket ((source driver).budget p) p (Mixed.boardFor s' t) f' (hd xs) t'))
    (jump : Proof Δ (routes (tableAt p) (Annotation.left t') (Annotation.counter t') (Annotation.frame t'))) :
    let N := (source driver).budget p
    let b := Mixed.boardFor s' t
    Synced Δ driver p (.unary .succ i) (Mixed.traceFor (wholeTape g b (lhs x)) t')
      (Mixed.boardFor (offered N g b (lhs x)) t')
      (Mixed.nextFor t' (argument b (Facts.pt w .zero) (lhs x) (hd xs) (lhs (rhs x)))) := by
  have control := recover s' live savedKey
  exact renewedReturn old kind (.conjLeft control) (.conjRight control) edge ticket jump

end Seal.Regular
end Ledger
end Depth
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
