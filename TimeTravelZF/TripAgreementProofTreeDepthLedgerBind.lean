import TimeTravelZF.TripAgreementProofTreeDepthLedgerRules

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

def pairAt (labels s v i k l r : Term n) :=
  Formula.conj (Member.valid labels s (Env.get (Env.obj v) .zero)
    (Env.get (Env.obj v) (plus i .one)) l)
    (Subject.valid labels s (Env.get (Env.obj v) .zero) r k)

def bind (w : Term n) (h : Proof Δ (.conj (Member.valid labels s j (Env.get (Env.obj w) i) a)
    (Subject.valid labels s j b k))) :
    Proof Δ (pairAt labels s (Env.extended false w j) i k a b) := by
  have eq := Proof.conjLeft (Env.extendEq (Δ := Δ) false w j)
  have newPt := (Env.readMap eq .zero).eqTrans (Env.first _ _)
  have succ : Proof Δ (.eq (plus i .one) (.unary .succ i)) :=
    (addSucc i .zero).eqTrans (mapOne .succ (addZero _))
  have oldPt := (mapTwo getDefault eq succ).eqTrans (Env.next _ _ _)
  have pos := Proof.conjLeft (Proof.conjRight (Proof.conjRight h))
  exact .conjIntro (Member.subject (replaceBound (.refl _) (mapOne .succ newPt.symmEq) pos)
    (reflex _ newPt) (Member.target (reflex _ oldPt.symmEq) (.conjLeft h)))
    (Subject.change newPt.symmEq (.refl _) (.refl _) (.conjRight h))

def upBody {a b : Num} (checked : Proof Δ (Truth.checked w ctx xs cs))
    (same : Builds Δ (Encode.env Γ) ctx) (hit : F.lt b a ∈ Γ)
    (top : Proof Δ (Subject.valid labels s (Env.get (Env.obj w) i) x (Truth.value w a))) :
    let k := Truth.value w b
    let v := Env.extended false w (Row.selected k x)
    Proof Δ (pairAt labels s v i k (tagTerm 1 (Row.retained k x)) (tagTerm 1 (Row.suffix k x))) :=
  bind w (up checked same hit top)

def supplyBody (N z k : Term n) (sync : Proof Δ (.eq (size labels) (Support.clock s)))
    (tag : Proof Δ (tagged labels s (Env.get (Env.obj w) i) bank))
    (lt : Proof Δ (validAt (count s) (Env.get (Env.obj w) i))) :
    let l := Term.unary .succ k
    let v := Env.extended false w (plus (count s) k)
    let path := Bank.trace (count s) k
    Proof Δ (pairAt (supplyLabels labels l) (output N s z l) v i k
      (tagTerm 1 (push (Env.get (Env.obj w) i) path)) (tagTerm 1 path)) :=
  bind w (Member.supply N z k sync tag lt)

def bankBody (N g w : Term n) (sync : Proof Δ (.eq (size labels) (Support.clock s))) :
    let v := Env.extended false w (plus (count s) (.numeral 6))
    Proof Δ (tagged (bankLabels labels) (Multi.bankBoard N s g) (Env.get (Env.obj v) .zero) bank) := by
  have eq := Proof.conjLeft (Env.extendEq (Δ := Δ) false w (plus (count s) (.numeral 6)))
  exact reindexTag ((Env.readMap eq .zero).eqTrans (Env.first _ _)).symmEq (bankTop _ _ sync)

end Ledger
end Depth
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
