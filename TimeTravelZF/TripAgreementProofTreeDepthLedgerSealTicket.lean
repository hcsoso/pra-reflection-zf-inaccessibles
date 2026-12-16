import TimeTravelZF.TripAgreementProofTreeDepthLedgerSealOpen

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

namespace Seal
variable {tape bound e yes : Term n}

def payload (i j yes : Term n) := pair i (pair j yes)
def code (l r i j yes : Term n) := Env.frozen 5 l r (payload i j yes)

def record (k data body : Term n) := tagTerm 1 (pair k (pair data body))
def content (tape k : Term n) := snd (rhs (Env.get tape k))

/-- A single history lookup, strictly below the enclosing proof's cutoff.
The row repeats its own index so that equal payloads do not identify pages. -/
def ticket (tape bound k data : Term n) :=
  Formula.conj (Internal.lower bound (.unary .succ k))
    (Travel.slot tape k (record k data (content tape k)))

def issue (lt : Proof Δ (Internal.lower bound (.unary .succ k)))
    (hit : Proof Δ (Travel.slot tape k (record k x b))) :
    Proof Δ (ticket tape bound k x) := by
  have body : Proof Δ (.eq (content tape k) b) :=
    Annotation.tail (Annotation.tail ((tailEqOf (Inputs.value hit)).eqTrans (tailEq _ _)))
  exact .conjIntro lt (hit.eqTrans (mapOne .succ (mapTwo .nodeCode (.refl _)
    (mapTwo .pairCode (.refl _) (mapTwo .pairCode (.refl _) body.symmEq)))))

def reticket (idx : Proof Δ (.eq k l)) (eq : Proof Δ (.eq x y))
    (ok : Proof Δ (ticket tape bound k x)) : Proof Δ (ticket tape bound l y) :=
  issue (replaceBound (.refl _) (mapOne .succ idx) (.conjLeft ok))
    (((mapTwo Lists.lookup (.refl _) idx.symmEq).eqTrans (.conjRight ok)).eqTrans
      (mapOne .succ (mapTwo .nodeCode (.refl _)
        (mapTwo .pairCode idx (mapTwo .pairCode eq (.refl _))))))

def extendTicket (E : Extends tape next) (lt : Proof Δ (Internal.lower b bound))
    (h : Proof Δ (ticket tape bound k x)) : Proof Δ (ticket next b k x) :=
  issue (extendBound lt (.conjLeft h)) (E (.conjRight h))

def loc (s l r a d : Term n) :=
  Formula.conj (Travel.slot (dots s) l a) (.conj (Travel.slot (dots s) r d)
    (.conj (.eq (fst a) .one) (.conj (.eq (fst d) .one)
      (.eq (history d) (snoc (history a) l)))))

def readLoc (h : Proof Δ (loc s l r a d)) :
    Located Δ s l r (size (history a)) a d :=
  ⟨.conjLeft h,.conjLeft (.conjRight h),⟨.conjLeft (.conjRight (.conjRight h)),
    .conjLeft (.conjRight (.conjRight (.conjRight h))),.refl _,
    .conjRight (.conjRight (.conjRight (.conjRight h)))⟩⟩

def writeLoc (h : Located Δ s l r k a d) : Proof Δ (loc s l r a d) :=
  .conjIntro h.key (.conjIntro h.mark (.conjIntro h.shape.keyRoof
    (.conjIntro h.shape.markRoof h.shape.last)))

end Seal
end Ledger
end Depth
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
