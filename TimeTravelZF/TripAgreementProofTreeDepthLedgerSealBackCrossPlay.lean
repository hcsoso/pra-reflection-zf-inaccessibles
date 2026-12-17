import TimeTravelZF.TripAgreementProofTreeDepthLedgerSealBackCross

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

open Annotation (origin)
open Support.Check.Origin (Answer)
open Support.Check (chosen)

def finalBoard (N g s t : Term n) :=
  let w := Annotation.frame t
  crossed N (restored N s t) (seedAt N g s t) (rep w) (Exit.key w)

def lastHistory (N g s t : Term n) :=
  push (cross (restored N s t) (rep (Annotation.frame t))) (drawnHistory N g s t)

def guardsAt (g : Term n) (data : Answer Δ N s f t r h c .one) :
    let w := Annotation.frame t
    let q := rep w
    let k := Exit.key w
    let a := priorPoint N q k
    let l := Term.unary .pred q
    let v := restored N s t
    let x := seedAt N g s t
    let o := originAt N v x
    Travel.Guards Δ N (drawn N g s t) l q (plus (count v) (.numeral 2)) (offset v) l
      a (Support.point N q k .one) (fresh N o) (Birth.mark N o) (Support.marked N v x) a l := by
  have extra := Proof.impElim data.page.graph (.refl _)
  exact crossGuards _ (Denials.prefixSlot _ _ _ _ _ _ (.conjLeft extra))
    (Denials.prefixSlot _ _ _ _ _ _ data.page.dots.before)
    (Proof.conjLeft (Proof.conjRight extra)) (extendBound data.paid (Denials.positive _))

def playCross (data : Answer Δ N s f t r h c .one)
    (old : Proof Δ (Anchor.valid N (Mixed.traceFor g t) (Mixed.boardFor s t)))
    (board : Proof Δ (Color.Checked.state (Mixed.boardFor s t))) :
    let q := rep (Annotation.frame t)
    Multi.Played Δ N (Mixed.traceFor g t) (Mixed.boardFor s t)
      (push (cross (restored N s t) q) (batch q (seedAt N g s t)))
      (lastHistory N g s t) (finalBoard N g s t) :=
  (playback data old board).trip (guardsAt g data)

def blank (l : Term n) := Support.Check.Origin.next l (.numeral 2)

def beforeCross (g : Term n) (data : Answer Δ N s f t r h c .one)
    (full : Proof Δ (Full.completeAt labels tape N p s log stack trees t r arg out)) :
    Archives Δ (blank labels) (blank tape) N p (drawn N g s t) log stack trees := by
  have prior := restoredArchives data full
  have pages := prior.frozen.pagesOk
  exact prior.draw _ _ (blankDraw _ _) (blankRise _ _) (blankRise _ _)
    (LeftPlan.Pages.plain pages _ _) (TapeGeometry.advance _ (blankRise _ _) (.conjLeft pages)
      (LeftPlan.Pages.board pages) (LeftPlan.Pages.records pages) prior.tapeOk)

def afterCross (g : Term n) (data : Answer Δ N s f t r h c .one)
    (full : Proof Δ (Full.completeAt labels tape N p s log stack trees t r arg out)) :
    Archives Δ (blank labels) (blank tape) N p (finalBoard N g s t) log stack trees := by
  have prior := beforeCross g data full
  have guards := guardsAt g data
  exact prior.trip guards.past (Color.Checked.trip guards (LeftPlan.Pages.board prior.frozen.pagesOk))

end Seal.Back
end Ledger
end Depth
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
