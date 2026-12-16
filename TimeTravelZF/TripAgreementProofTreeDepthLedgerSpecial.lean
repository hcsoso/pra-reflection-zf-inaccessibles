import TimeTravelZF.TripAgreementProofTreeDepthLedgerInvariant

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

variable {arg out : Term n}

def resumed (labels N p s log stack trees t r arg out : Term n) :=
  checks labels N p (Mixed.boardFor s t) log stack trees
    (push (sourceF r) (Links.context r)) (shifted arg (origin t) (Annotation.deps t))
    (push out (Env.get trees (Links.number r)))

def special (driver : Program 4) (gate : Program 1)
    (p i g s log stack trees t r arg out labels : Term n) :=
  let N := (source driver).budget p
  Formula.conj (synced driver p (.unary .succ i) (Mixed.traceFor g t) (Mixed.boardFor s t)
      (Mixed.nextFor t arg))
    (.conj (Mixed.destination gate t r)
    (.conj (Store.live (Mixed.boardFor s t) (Mixed.frameFor t))
    (.conj (Store.returned N p s log stack trees (Mixed.frameFor t) t r arg out)
    (.conj (.eq (Annotation.left t) .zero)
    (.conj (Depth.sites gate log)
    (.conj (Depth.origins log) (resumed labels N p s log stack trees t r arg out)))))))

def encodeSpecial (old : SpecialReturn Δ driver gate p i g s log stack trees t r arg out)
    (checksAt : Proof Δ (resumed labels ((source driver).budget p) p s log stack trees t r arg out)) :
    Proof Δ (special driver gate p i g s log stack trees t r arg out labels) :=
  .conjIntro (encodeSync old.back.run) (.conjIntro old.back.site
    (.conjIntro old.back.bindings (.conjIntro old.back.data
    (.conjIntro old.zero (.conjIntro old.sites (.conjIntro old.past checksAt))))))

variable (a₀ : Proof Δ (special driver gate p i g s log stack trees t r arg out labels))
include a₀
def decodeSpecial : SpecialReturn Δ driver gate p i g s log stack trees t r arg out := by
  have h := Proof.conjRight a₀
  have b := Proof.conjRight h
  have d := Proof.conjRight (Proof.conjRight b)
  exact ⟨⟨decodeSync (.conjLeft a₀),.conjLeft h,.conjLeft b,.conjLeft (.conjRight b)⟩,
    .conjLeft d,.impElim (.conjLeft (.conjLeft h)) (.conjLeft d),
    .conjLeft (.conjRight d),.conjLeft (.conjRight (.conjRight d))⟩

def extractSpecial :
    Proof Δ (resumed labels ((source driver).budget p) p s log stack trees t r arg out) :=
  .conjRight (.conjRight (.conjRight (.conjRight (.conjRight (.conjRight (.conjRight a₀))))))

end Ledger
end Depth
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
