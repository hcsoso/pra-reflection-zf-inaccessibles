import TimeTravelZF.TripAgreementProofTreeDepthLedgerPayload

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

/-- Payloads are required precisely at targets whose labels permit
row reads. An insertion has label 1 even if a trip changes its index. -/
def needed (flag mark : Term n) (P : Formula n) :=
  Formula.imp (.eq flag .zero) (.conj (.imp (.eq (hd mark) (.numeral 2)) P)
    (.imp (.eq (hd mark) (.numeral 3)) P))

def valid (labels s i j x : Term n) :=
  Formula.conj (member labels s j x)
    (needed (flagAt s j) (nameAt labels s j) (Payload.valid labels s i x))

def introduce (edge : Proof Δ (member labels s j x)) (p : Proof Δ (Payload.valid labels s i x)) :
    Proof Δ (valid labels s i j x) :=
  .conjIntro edge (.impIntro (.conjIntro (.impIntro (PRA.under _ (PRA.under _ p)))
    (.impIntro (PRA.under _ (PRA.under _ p)))))

def map {P Q : Formula n} (e : Proof Δ (.eq flag a)) (d : Proof Δ (.eq mark b))
    (h : Proof Δ (needed flag mark P))
    (step : ∀ {A B : Formula n}, Proof (A :: B :: Δ) P → Proof (A :: B :: Δ) Q) :
    Proof Δ (needed a b Q) := by
  let B := Formula.eq a .zero
  have prior := Proof.impElim (PRA.under B h) ((PRA.under B e).eqTrans assumeEq)
  have eq := PRA.under B (headEqOf d)
  exact .impIntro (.conjIntro
    (.impIntro (step (.impElim (PRA.under _ (.conjLeft prior)) ((PRA.under _ eq).eqTrans assumeEq))))
    (.impIntro (step (.impElim (PRA.under _ (.conjRight prior)) ((PRA.under _ eq).eqTrans assumeEq)))))

def sealed (tag : Proof Δ (Travel.slot labels (timeAt s j) (Support.Check.Origin.label c xs))) :
    Proof Δ (valid labels s i j x) := by
  have h : Proof Δ (needed (flagAt s j) (Support.Check.Origin.label c xs)
      (Payload.valid labels s i x)) :=
    .impIntro (.conjIntro (inactive (by decide)) (inactive (by decide)))
  exact .conjIntro (insertion tag) (map (.refl _) (Inputs.value tag).symmEq h id)

def covered (flag : Proof Δ (.eq (flagAt s j) .one)) :
    Proof Δ (valid labels s i j x) :=
  .conjIntro (fromRoof flag) (.impIntro (.absurd (.impElim (.succNotZero .zero)
    ((PRA.under _ flag.symmEq).eqTrans assumeEq))))

def bankRead (tag : Proof Δ (tagged labels s j bank)) (h : Proof Δ (valid labels s i j x)) :
    Proof Δ (Payload.valid labels s i x) := by
  have e := Inputs.value (Proof.conjRight tag)
  exact .impElim (.conjLeft (.impElim (.conjRight h) (.conjLeft tag)))
    ((headEqOf e).eqTrans (headEq _ _))

def rowRead (tag : Proof Δ (tagged labels s j (row k))) (h : Proof Δ (valid labels s i j x)) :
    Proof Δ (.conj (Payload.valid labels s i x) (Internal.lower k (.unary .succ (Row.level x)))) := by
  have e := Inputs.value (Proof.conjRight tag)
  have eq := (headEqOf e).eqTrans (headEq _ _)
  exact .conjIntro (.impElim (.conjRight (.impElim (.conjRight h) (.conjLeft tag))) eq)
    (.conjRight (rowSlots tag (reflex _ (.refl _)) (.conjLeft h)))

def earlier (h : Proof Δ (Subject.valid labels s i x j)) (lt : Proof Δ (Internal.lower j (.unary .succ k))) :
    let b := Row.selected k x
    Proof Δ (.conj (valid labels s b i (tagTerm 1 (Row.retained k x)))
      (Subject.valid labels s b (tagTerm 1 (Row.suffix k x)) k)) :=
  .conjIntro (introduce (retainedMember (Subject.tag h) (.conjLeft (.conjRight (.conjLeft h))) lt)
    (Payload.earlier h lt)) (Subject.earlier h lt)
end Member
end Ledger
end Depth
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
