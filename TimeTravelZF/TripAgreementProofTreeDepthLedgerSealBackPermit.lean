import TimeTravelZF.TripAgreementProofTreeDepthLedgerSealBackEdge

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

open Support (inc)
open Annotation (origin)
open Support.Check.Origin (first second unbind)

/-- A local index for the copy induction. It never enters the proof log. -/
def indexNote (N q k u : Term n) :=
  let a := keyPoint N q k
  Annotation.encode (inc q) (inc (inc q)) (inc q) a (markPoint N q k) u a .zero .zero .zero .zero

def permit (src : Support.Evidence Δ N s q k b u)
    (diag : Diagonal Δ s) (paid : Proof Δ (Internal.lower N (required f))) :
    Proof Δ (Path.Copy.authorized N p s f (indexNote N q k u)) := by
  have G := guards src (extendBound paid (Denials.positive _)) diag
  have len := (mapOne Lists.size (historyOne (Δ := Δ) N (inc q) (inc k))).eqTrans (rangeSize _)
  have hist := (historyOne (Δ := Δ) N (inc (inc q)) (inc (inc k))).eqTrans
    ((rangeNext (inc q)).eqTrans (mapTwo Batch.extend (.refl _) (historyOne N (inc q) (inc k)).symmEq))
  have held : Proof Δ (Denials.held N (fst s) (dots s) (inc q) (inc (inc q)) (inc q)
      (keyPoint N q k) (markPoint N q k) u (keyPoint N q k) f) :=
    .conjIntro G.key (.conjIntro G.upper (.conjIntro G.roof (.conjIntro (pairFields.left _ _)
      (.conjIntro len (.conjIntro hist (.conjIntro G.past (.conjIntro G.pivot
        (.conjIntro G.full (replaceBound G.full.symmEq (.refl _) paid)))))))))
  have ticket : Proof Δ (Mixed.useAt N p s (inc q) (inc (inc q)) (inc q)
      (keyPoint N q k) (markPoint N q k) u (keyPoint N q k) .zero f .zero) :=
    .conjIntro src.width (.conjIntro (.impIntro (.absurd (.impElim (.logical (.premise .zero)) (.refl _))))
      (.conjIntro held G.identified))
  exact .conjRight (Mixed.construct .zero .zero ticket)

def middleRank (a h d : Term n) :
    Proof Δ (Internal.lower (Denials.rank (tagTerm 10 (targetJoin a (targetJoin h d)))) (Denials.rank h)) :=
  first (second (unbind (withinSelf _)))

def indexBoard (N s q k u : Term n) :
    Proof Δ (.eq (Mixed.boardFor s (indexNote N q k u)) (destination N s q k u)) := by
  have e0 := Proof.refl (Δ := Δ) (indexNote N q k u)
  have e1 := Annotation.tail e0
  have e2 := Annotation.tail e1
  have e3 := Annotation.tail e2
  have e4 := Annotation.tail e3
  have e5 := Annotation.tail e4
  have e6 := Annotation.tail e5
  have fields := mapTwo .pairCode (Annotation.head e3) (mapTwo .pairCode (Annotation.head e4)
    (mapTwo .pairCode (Annotation.head e6) (mapTwo .pairCode (Annotation.head e2) (Annotation.head e1))))
  exact mapTwo .pairCode (.refl _) (mapThree Trip.pasteBoard (Annotation.head e5) (.refl _) fields)

def indexLength (N q k u : Term n) :
    Proof Δ (.eq (.unary .succ (origin (indexNote N q k u))) (shift q)) := by
  have e := Annotation.head (Annotation.tail (Annotation.tail (Proof.refl (Δ := Δ) (indexNote N q k u))))
  exact (mapOne .succ e).eqTrans (twoEq _).symmEq

def indexYes (N q k u x : Term n) :
    Proof Δ (.eq (Cert.sent (origin (indexNote N q k u)) (lhs (rhs (rhs x)))) (yes q x)) :=
  mapTwo sendCode (.refl _) (indexLength _ _ _ _)

end Seal.Back
end Ledger
end Depth
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
