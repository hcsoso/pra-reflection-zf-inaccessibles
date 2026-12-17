import TimeTravelZF.TripAgreementProofTreeDepthLedgerSealPlanSupply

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

namespace Seal.TraceOrder

def reindex (e : Proof Δ (.eq x y)) (l : Proof Δ (.eq i j)) (h : Proof Δ (valid s i x)) :
    Proof Δ (valid s j y) := by
  have path := tailEqOf e
  have len := mapOne Lists.size (tailEqOf path)
  have start := mapTwo .sub (headEqOf path) len
  exact .conjIntro ((mapTwo (Inputs.check Steps.test) len.symmEq
    (mapTwo .pairCode (.refl _) start.symmEq)).eqTrans (.conjLeft h))
    (sameAt (headEqOf path) l (.conjRight h))

def payload (labels s i x : Term n) :=
  Formula.conj (Payload.valid labels s i x) (valid s i (Row.chain x))

def packPayload (j : Term n) (h : Proof Δ (Subject.valid labels s i (tagTerm 1 t) k))
    (path : Proof Δ (valid s i (tagTerm 1 t))) :
    Proof Δ (payload labels s i (tagTerm 1 (push j t))) := by
  have eq : Proof Δ (.eq (Row.tail (tagTerm 1 (push j t))) t) :=
    (tailEqOf (tailEq _ _)).eqTrans (tailEq _ _)
  exact .conjIntro (Payload.pack j h)
    (reindex (mapTwo .nodeCode (.refl _) eq.symmEq) (.refl _) path)

def pastePayload (b d u v j z : Term n) (h : Proof Δ (payload labels s i x)) :
    Proof Δ (payload labels (result s b d u v j z) (plus (width u) i)
      (.binary sendCode x (width u))) := by
  have P := Proof.conjLeft h
  exact .conjIntro (Payload.paste _ _ _ _ _ _ P)
    (reindex (sendChain _ (.conjLeft P)) (.refl _)
      (paste _ _ _ _ _ _ (.conjLeft (.conjRight P)) (.conjRight h)))

def earlierPayload (ok : Proof Δ (Floyd.physical s)) (diag : Diagonal Δ s)
    (h : Proof Δ (Subject.valid labels s i x j)) (path : Proof Δ (valid s i x))
    (lt : Proof Δ (Internal.lower j (.unary .succ k))) :
    Proof Δ (payload labels s (Row.selected k x) (tagTerm 1 (Row.retained k x))) :=
  packPayload _ (Subject.earlier h lt) (.conjRight (earlier ok diag (.conjLeft h) path lt))

def issuedPayload (N k j : Term n) (sync : Proof Δ (.eq (size labels) (Support.clock s)))
    (h : Proof Δ (Bank.safe s x)) (link : Proof Δ (boundedEdge s (Bank.top x) i)) :
    let l := Term.unary .succ k
    Proof Δ (payload (supplyLabels labels l) (output N s (Bank.base x) l) (plus (count s) k)
      (tagTerm 1 (push j (Bank.trace (count s) k)))) :=
  packPayload _ (Subject.issue _ _ _ sync) (.conjLeft (IssueOrder.traceAt N k h link))

def pasteBank (b d u v j z : Term n) (safe : Proof Δ (Bank.safe s x))
    (link : Proof Δ (boundedEdge s (Bank.top x) i)) :
    Proof Δ (boundedEdge (result s b d u v j z) (Bank.top (.binary sendCode x (width u)))
      (plus (width u) i)) := by
  have shape := (mapTwo sendCode (Proof.conjLeft safe) (Proof.refl (width u))).eqTrans
    (Bank.shiftRow _ _ _ _)
  have a := (tailEqOf shape).eqTrans (tailEq _ _)
  have top := (headEqOf ((tailEqOf a).eqTrans (tailEq _ _))).eqTrans (headEq _ _)
  exact TriggerDraw.shiftEdge top.symmEq (.refl _) (shiftedEdge _ _ _ _ _ _ link)

end Seal.TraceOrder
end Ledger
end Depth
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
