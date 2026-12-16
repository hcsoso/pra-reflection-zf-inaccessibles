import TimeTravelZF.TripAgreementProofTreeDepthLedgerBlockMove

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

open Bank (trace)
namespace Chain
/-- The top coordinate and the row level determine the start of the
block. A separate witness for the start is unnecessary. -/
def base (x k : Term n) := Term.binary .sub (hd (tl x)) k
def valid (labels s x k : Term n) :=
  Formula.conj (listTag x) (.conj (.eq (tl x) (trace (base x k) k))
    (Block.valid labels s (base x k) k))

def make (tag : Proof Δ (listTag x)) (e : Proof Δ (.eq (tl x) (trace a k)))
    (h : Proof Δ (Block.valid labels s a k)) : Proof Δ (valid labels s x k) := by
  have top := (mapOne .leftCode (mapOne .pred e)).eqTrans (headEq _ _)
  have eq : Proof Δ (.eq (base x k) a) := (mapTwo .sub top (.refl _)).eqTrans (cancelAdd _ _)
  have path := mapTwo .nodeCode (mapTwo .add eq (.refl k)) (mapTwo trailCode (.refl k) eq)
  exact .conjIntro tag (.conjIntro (e.eqTrans path.symmEq)
    ((mapTwo (Inputs.check Block.test) (.refl _) (mapTwo .pairCode (.refl _)
      (mapTwo .pairCode (.refl _) eq))).eqTrans h))

def atTop (h : Proof Δ (valid labels s x k)) :
    Proof Δ (tagged labels s (hd (tl x)) (row k)) := by
  have parts := Proof.conjRight h
  have e := (mapOne .leftCode (mapOne .pred (Proof.conjLeft parts))).eqTrans (headEq _ _)
  exact reindexTag e.symmEq (.conjRight (Block.read (.conjRight parts) (withinSelf _)))

def issue (N x k : Term n) (sync : Proof Δ (.eq (size labels) (Support.clock s))) :
    let l := Term.unary .succ k
    Proof Δ (valid (supplyLabels labels l) (output N s x l) (tagTerm 1 (trace (count s) k)) k) :=
  make (headEq _ _) (tailEq _ _) (Block.issued N x k sync)

def extend (E : Extends labels next) (h : Proof Δ (valid labels s x k)) :
    Proof Δ (valid next s x k) :=
  .conjIntro (.conjLeft h) (.conjIntro (.conjLeft (.conjRight h))
    (Block.extend E (.conjRight (.conjRight h))))

def advance (N z l : Term n) (h : Proof Δ (valid labels s x k)) :
    Proof Δ (valid labels (output N s z l) x k) :=
  .conjIntro (.conjLeft h) (.conjIntro (.conjLeft (.conjRight h))
    (Block.advance _ _ _ (.conjRight (.conjRight h))))

def restore (b d v j z : Term n) (h : Proof Δ (valid labels (view s u) x k)) :
    Proof Δ (valid labels (result s b d u v j z) x k) :=
  .conjIntro (.conjLeft h) (.conjIntro (.conjLeft (.conjRight h))
    (Block.restore _ _ _ _ _ (.conjRight (.conjRight h))))

def paste (b d u v j z : Term n) (h : Proof Δ (valid labels s x k)) :
    Proof Δ (valid labels (result s b d u v j z) (.binary sendCode x (width u)) k) :=
  make ((Atomic.sendHead _ _).eqTrans (.conjLeft h))
    (sendTrace _ (.conjLeft h) (.conjLeft (.conjRight h)))
    (Block.paste _ _ _ _ _ _ (.conjRight (.conjRight h)))

def smaller (h : Proof Δ (valid labels s x j)) (lt : Proof Δ (Internal.lower j (.unary .succ k))) :
    Proof Δ (valid labels s (tagTerm 1 (Row.suffix k x)) k) :=
  make (headEq _ _) ((tailEq _ _).eqTrans (exactSuffix (.conjLeft (.conjRight h)) lt))
    (Block.shorten (.conjRight (.conjRight h)) (withinPrev lt))

def earlier (h : Proof Δ (valid labels s x j)) (lt : Proof Δ (Internal.lower j (.unary .succ k))) :
    Proof Δ (.conj (tagged labels s (Row.selected k x) (row k))
      (member labels s (hd (tl x)) (tagTerm 1 (Row.retained k x)))) :=
  .conjIntro (reindexTag (mapOne .leftCode (mapOne .pred (tailEq _ _))) (atTop (smaller h lt)))
    (retainedMember (atTop h) (.conjLeft (.conjRight h)) lt)
end Chain
end Ledger
end Depth
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
