import TimeTravelZF.TripAgreementProofTreeDepthLedgerMemberMove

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
def descend (top : Proof Δ (Subject.valid labels s j y k))
    (h : Proof Δ (valid labels s i j x)) :
    Proof Δ (.conj (Subject.valid labels s i (Row.chain x) (Row.level x))
      (Internal.lower k (.unary .succ (Row.level x)))) := by
  have read := rowRead (Subject.tag top) h
  exact .conjIntro (.conjRight (.conjLeft read)) (.conjRight read)

/-- Recover the smaller row from the membership proof alone, with the
original row as the target. No separate copy of the smaller proof is used. -/
def recover (top : Proof Δ (Subject.valid labels s j y k))
    (h : Proof Δ (valid labels s i j x))
    (e : Proof Δ (.eq (Row.tail x) t)) (d : Proof Δ (.eq (Row.level x) l)) :
    Proof Δ (Subject.valid labels s i (tagTerm 1 t) l) :=
  Subject.change (.refl _) (mapTwo .nodeCode (.refl _) e) d (.conjLeft (descend top h))

def roundTrip (top : Proof Δ (Subject.valid labels s i x j))
    (lt : Proof Δ (Internal.lower j (.unary .succ k))) :
    let p := Row.selected k x
    let arg := tagTerm 1 (Row.retained k x)
    Proof Δ (.conj (.eq (Row.level arg) k)
      (.conj (.eq (Row.chain arg) (tagTerm 1 (Row.suffix k x)))
        (Subject.valid labels s p (tagTerm 1 (Row.suffix k x)) k))) := by
  have mem := Proof.conjLeft (earlier top lt)
  have e : Proof Δ (.eq (Row.tail (tagTerm 1 (Row.retained k x))) (Row.suffix k x)) :=
    (tailEqOf (tailEq _ _)).eqTrans (tailEq _ _)
  have d := levelOf (retainedTrace (Proof.conjLeft (Proof.conjRight (Proof.conjLeft top))) lt)
  exact .conjIntro d (.conjIntro (mapTwo .nodeCode (.refl _) e) (recover top mem e d))

def copiedRead (b d u v k z : Term n) (top : Proof Δ (Subject.valid labels s j y l))
    (h : Proof Δ (valid labels s i j x)) :
    let arg := Term.binary sendCode x (width u)
    let t := result s b d u v k z
    Proof Δ (.conj (Subject.valid labels t (plus (width u) i) (Row.chain arg) (Row.level arg))
      (Internal.lower l (.unary .succ (Row.level arg)))) :=
  descend (Subject.paste _ _ _ _ _ _ top) (paste _ _ _ _ _ _ (.conjLeft (.conjRight top)) h)
end Member
end Ledger
end Depth
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
