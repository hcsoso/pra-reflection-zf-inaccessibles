import TimeTravelZF.TripAgreementProofTreeDepthLedgerMember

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

namespace Member

def extend (E : Extends labels next) (lt : Proof Δ (inRange labels (timeAt s j)))
    (h : Proof Δ (valid labels s i j x)) : Proof Δ (valid next s i j x) :=
  .conjIntro (extendMember E lt (.conjLeft h))
    (map (.refl _) (Inputs.value (E (Inputs.available lt))).symmEq (.conjRight h)
      (fun p => .conjIntro (.conjLeft p) (Subject.extend E (.conjRight p))))

def target (e : Proof Δ (related s j s k)) (h : Proof Δ (valid labels s i j x)) :
    Proof Δ (valid labels s i k x) :=
  .conjIntro (moveEdge e (.conjLeft h)) (map (.conjLeft e) (mapTwo getDefault (.refl _) (.conjRight e))
    (.conjRight h) (fun p => p))

def subject (pos : Proof Δ (validAt (count s) k)) (e : Proof Δ (related s k s i))
    (h : Proof Δ (valid labels s i j x)) : Proof Δ (valid labels s k j x) :=
  .conjIntro (.conjLeft h) (map (.refl _) (.refl _) (.conjRight h)
    (fun p => .conjIntro (.conjLeft p)
      (Subject.replace (PRA.under _ (PRA.under _ pos)) (PRA.under _ (PRA.under _ e)) (.conjRight p))))

def advance (N z l : Term n) (pos : Proof Δ (validAt (count s) j))
    (h : Proof Δ (valid labels s i j x)) : Proof Δ (valid labels (output N s z l) i j x) := by
  have e := draw N z l pos
  exact .conjIntro (moveEdge e (.conjLeft h))
    (map (.conjLeft e) (mapTwo getDefault (.refl _) (.conjRight e)) (.conjRight h)
      (fun p => .conjIntro (.conjLeft p) (Subject.advance _ _ _ (.conjRight p))))

def restore (b d v k z : Term n) (pos : Proof Δ (validAt (count (view s u)) j))
    (h : Proof Δ (valid labels (view s u) i j x)) :
    Proof Δ (valid labels (result s b d u v k z) i j x) := by
  have e := thaw b d v k z pos
  exact .conjIntro (moveEdge e (.conjLeft h))
    (map (.conjLeft e) (mapTwo getDefault (.refl _) (.conjRight e)) (.conjRight h)
      (fun p => .conjIntro (.conjLeft p) (Subject.restore _ _ _ _ _ (.conjRight p))))

def paste (b d u v k z : Term n) (pos : Proof Δ (validAt (count s) j))
    (h : Proof Δ (valid labels s i j x)) :
    Proof Δ (valid labels (result s b d u v k z) (plus (width u) i) (plus (width u) j)
      (.binary sendCode x (width u))) := by
  have e := trip b d u v k z pos
  exact .conjIntro (copyMember _ e (.conjLeft h))
    (map (.conjLeft e) (mapTwo getDefault (.refl _) (.conjRight e)) (.conjRight h)
      (fun p => Payload.paste _ _ _ _ _ _ p))

def supply (N x k : Term n) (sync : Proof Δ (.eq (size labels) (Support.clock s)))
    (tag : Proof Δ (tagged labels s i bank)) (lt : Proof Δ (validAt (count s) i)) :
    let l := Term.unary .succ k
    let t := output N s x l
    let book := supplyLabels labels l
    let pt := plus (count s) k
    let trail := Bank.trace (count s) k
    Proof Δ (.conj (valid book t pt i (tagTerm 1 (push i trail)))
      (Subject.valid book t pt (tagTerm 1 trail) k)) :=
  .conjIntro (introduce (.conjLeft (issueTop N x k sync tag lt)) (Payload.supply _ _ _ _ sync))
    (Subject.issue _ _ _ sync)
end Member
end Ledger
end Depth
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
