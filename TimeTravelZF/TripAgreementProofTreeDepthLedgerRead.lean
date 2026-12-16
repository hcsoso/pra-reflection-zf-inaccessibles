import TimeTravelZF.TripAgreementProofTreeDepthLedgerPoint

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

def bankSlots (tag : Proof Δ (tagged labels t j bank)) (moved : Proof Δ (related s i t j))
    (h : Proof Δ (member labels s i x)) : Proof Δ (listTag x) :=
  atBank (invert tag moved h)

def rowSlots (tag : Proof Δ (tagged labels t j (row k))) (moved : Proof Δ (related s i t j))
    (h : Proof Δ (member labels s i x)) :
    Proof Δ (.conj (listTag x) (Internal.lower k (.unary .succ (Row.level x)))) :=
  atRow (invert tag moved h)

variable (old : Proof Δ (Store.state N p s log stack trees y ctx xs ann refs ms cs))
    (guard : Proof Δ (Guard.state N p s log stack trees ctx xs cs))
    (deep : Proof Δ (Deep.state log trees ctx xs cs))
include old guard deep

def bankRead (hit : Proof Δ (mem ctx (joinCode 1 b a)))
    (tag : Proof Δ (tagged labels s j bank)) (moved : Proof Δ (related s i s j))
    (h : Proof Δ (member labels s i (Exit.get ctx xs (joinCode 1 b a))))
    (denied : Proof Δ (mem ctx (neg (tagTerm 11 (Row.atZero b))))) :
    let x := Exit.get ctx xs (joinCode 1 b a)
    let f := tagTerm 11 (Row.atZero b)
    let arg := Term.unary (rowValue false) x
    let c := Row.bankTree y b x
    Proof Δ (.conj (Guard.returned N p s log stack trees ctx ann refs cs f arg c)
      (Deep.returned log trees ctx ann refs cs f arg c)) :=
  .conjIntro (Guard.bankMember old guard hit (bankSlots tag moved h) denied)
    (Deep.bankMember old deep _ denied)

def rowRead {c : Num} (hit : Proof Δ (mem ctx (joinCode 1 b a)))
    (tag : Proof Δ (tagged labels s j (row (Truth.value y c)))) (moved : Proof Δ (related s i s j))
    (h : Proof Δ (member labels s i (Exit.get ctx xs (joinCode 1 b a))))
    (denied : Proof Δ (mem ctx (neg (tagTerm 11 (joinCode 9 (Row.below (val (num c))) (Row.atZero b)))))) :
    let x := Exit.get ctx xs (joinCode 1 b a)
    let f := tagTerm 11 (joinCode 9 (Row.below (val (num c))) (Row.atZero b))
    let arg := Term.unary (rowValue true) x
    let tree := Row.downTree y b (val (num c)) x
    Proof Δ (.conj (Guard.returned N p s log stack trees ctx ann refs cs f arg tree)
      (Deep.returned log trees ctx ann refs cs f arg tree)) := by
  have inv := rowSlots tag moved h
  exact .conjIntro (Guard.rowDown old guard hit (.conjLeft inv) denied)
    (Deep.rowDown old deep (.conjRight inv) denied)

end Ledger
end Depth
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
