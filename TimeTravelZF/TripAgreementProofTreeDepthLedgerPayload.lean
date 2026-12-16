import TimeTravelZF.TripAgreementProofTreeDepthLedgerSubjectMove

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

namespace Payload
def valid (labels s i x : Term n) :=
  Formula.conj (listTag x) (Subject.valid labels s i (Row.chain x) (Row.level x))

def pack (j : Term n) (h : Proof Δ (Subject.valid labels s i (tagTerm 1 t) k)) :
    Proof Δ (valid labels s i (tagTerm 1 (push j t))) := by
  have eq : Proof Δ (.eq (Row.tail (tagTerm 1 (push j t))) t) :=
    (tailEqOf (tailEq _ _)).eqTrans (tailEq _ _)
  have e := eq.eqTrans (tailEq (.numeral 1) t).symmEq
  have level := (mapOne Lists.size (tailEqOf e)).eqTrans (Chain.level (.conjLeft h))
  exact .conjIntro (headEq _ _) (Subject.change (.refl _) (mapTwo .nodeCode (.refl _) eq.symmEq)
    level.symmEq h)

def paste (b d u v j z : Term n) (h : Proof Δ (valid labels s i x)) :
    Proof Δ (valid labels (result s b d u v j z) (plus (width u) i) (.binary sendCode x (width u))) :=
  .conjIntro ((Atomic.sendHead _ _).eqTrans (.conjLeft h))
    (Subject.change (.refl _) (sendChain _ (.conjLeft h)) (sendLevel _ (.conjLeft h)).symmEq
      (Subject.paste _ _ _ _ _ _ (.conjRight h)))

def supply (N x j k : Term n) (sync : Proof Δ (.eq (size labels) (Support.clock s))) :
    let l := Term.unary .succ k
    Proof Δ (valid (supplyLabels labels l) (output N s x l) (plus (count s) k)
      (tagTerm 1 (push j (Bank.trace (count s) k)))) :=
  pack j (Subject.issue N x k sync)

def earlier (h : Proof Δ (Subject.valid labels s i x j)) (lt : Proof Δ (Internal.lower j (.unary .succ k))) :
    Proof Δ (valid labels s (Row.selected k x) (tagTerm 1 (Row.retained k x))) :=
  pack _ (Subject.earlier h lt)
end Payload
end Ledger
end Depth
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
