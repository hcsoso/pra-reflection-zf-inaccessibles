import TimeTravelZF.TripAgreementProofTreeDepthLedgerSealBackCandidates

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

namespace Seal.Back
open Support.Check (rep)
variable {tape arg out : Term n}


namespace Uniform

open Arithmetic.Stopping

/-- The auxiliary state predicts legality one move ahead. Its program
does not occur in the schedule or in the stopping assumption. -/
structure Machine where
  start : Program 1
  advance : Program 3
  test : Program 2

namespace Machine
variable (M : Machine)

def state (p i : Term n) := Term.binary (.recNat M.start M.advance) i p

def checked (p i z : Term n) := Candidates.hit M.test (pair p i) z

def invariant : Program 2 :=
  M.test.apply₂ ((recNat M.start M.advance).apply₂ (.proj 1) (.proj 0))
    (pairCode.apply₂ (.proj 0) (.proj 1))

def data (driver : Program 4) : Stopping.Data :=
  { (source driver).data with invariant := M.invariant }

def expose (p i : Term n) :
    Proof Δ (.eq (.binary M.invariant p i) (.binary M.test (M.state p i) (pair p i))) := by
  let ts := Path.binaryArgs p i
  have left : Proof Δ (.eq (.app (.proj 0) ts) p) := .equation (.proj 0 ts)
  have right : Proof Δ (.eq (.app (.proj 1) ts) i) := .equation (.proj 1 ts)
  exact binaryComp M.test _ _ ts (binaryComp _ _ _ ts right left)
    (binaryComp .pairCode _ _ ts left right)

structure Local (driver : Program 4) where
  initial : ∀ {n : Nat} {Δ : List (Formula n)} {p : Term n},
    Proof Δ (.eq (.unary refuteZF p) .one) → Proof Δ (M.checked p .zero (.unary M.start p))
  step : ∀ {n : Nat} {Δ : List (Formula n)} {p i z : Term n},
    Proof Δ (M.checked p i z) → Proof Δ (M.checked p (.unary .succ i) (.ternary M.advance i z p))
  legal : ∀ {n : Nat} {Δ : List (Formula n)} {p i z : Term n},
    Proof Δ (M.checked p i z) → Proof Δ ((source driver).data.legalAt p (.unary .succ i))

def beginAt (h : M.Local driver) (ok : Proof Δ (.eq (.unary refuteZF p) .one)) :
    Proof Δ (.eq (.binary M.invariant p .zero) .one) :=
  (M.expose p .zero).eqTrans ((mapTwo M.test (recBase p M.start M.advance) (.refl _)).eqTrans
    (h.initial ok))

def nextAt (h : M.Local driver) (old : Proof Δ (.eq (.binary M.invariant p i) .one)) :
    Proof Δ (.conj (.eq (.binary M.invariant p (.unary .succ i)) .one)
      ((source driver).data.legalAt p (.unary .succ i))) := by
  have prev : Proof Δ (M.checked p i (M.state p i)) := (M.expose p i).symmEq.eqTrans old
  exact .conjIntro ((M.expose p _).eqTrans
    ((mapTwo M.test (recStep i p M.start M.advance) (.refl _)).eqTrans (h.step prev))) (h.legal prev)

def progress (h : M.Local driver) : (M.data driver).Progress where
  start := .impIntro (.conjIntro (M.beginAt h assumeEq) ((source driver).startLegal _))
  step := .impIntro (.impIntro (M.nextAt h (.conjLeft
    (.impElim (.logical (.premise (.succ .zero))) (.logical (.premise .zero))))))

def prefixes (h : M.Local driver) : Proof [] (M.data driver).allFrames :=
  (M.data driver).finitePrefixes (M.progress h)

def consistency (h : M.Local driver) : WithStop (onHistories boardMoves.legal) conZF :=
  boardMoves.consistency (M.progress h)

end Machine

end Uniform
end Seal.Back
end Ledger
end Depth
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
