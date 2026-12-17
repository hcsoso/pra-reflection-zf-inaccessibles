import TimeTravelZF.TripAgreementProofTreeDepthLedgerSealBackRecipient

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

open Support.Check.Scope (argsOf bodyOf)
open Support.Check.Origin (Answer colHole)
open Support.Check (chosen)
open Annotation (origin)
open SetLog (withSets)

def continueCollection (old : SpecialReturn Δ driver gate p i g s log stack trees t r arg out)
    (clr : Proof Δ (Clear.archive log))
    (full : Proof Δ (Full.completeAt labels tape ((source driver).budget p) p s log stack trees t r arg out))
    (tag : Proof Δ (SetLog.tag t 5))
    (parts : Proof Δ (SetLog.parts labels ((source driver).budget p) p s log t arg out 5))
    (data : Answer Δ ((source driver).budget p) s (sourceF r) t r
      (colHole (fst (bodyOf (Annotation.frame t))) (snd (bodyOf (Annotation.frame t))))
      (snd (bodyOf (Annotation.frame t))) .one)
    (slot : Proof Δ (Travel.slot (argsOf (Annotation.frame t)) (fst (bodyOf (Annotation.frame t)))
      (chosen (Annotation.frame t))))
    (step : ∀ {F : Formula n}, Full.Next (F :: Δ) driver gate p (.unary .succ i) R)
    (special : ∀ {F : Formula n}, Full.Handler (F :: Δ) driver gate p (.unary .succ i) R) :
    Proof Δ R := by
  let N := (source driver).budget p
  let w := Annotation.frame t
  let x := Cert.sent (origin t) arg
  let q := rep w
  let v := restored N s t
  let dest := recipient v q (lhs x) (argsOf w)
  have form := Proof.conjRight (Proof.conjRight (Proof.conjRight data.frame))
  have scope := Proof.impElim (Proof.conjRight (Proof.conjRight (Proof.conjRight form))) tag
  have early := Proof.conjLeft scope
  have edge := inputEdge old.back.data data full old.zero parts slot
  have board := LeftPlan.Pages.board (Proof.conjRight (Proof.conjRight (Proof.conjLeft full)))
  have graph := Proof.impElim data.page.graph (.refl _)
  have rows := compareRows (historyAfter g t) data.page.dots board graph early edge
  have joint := compareTarget (Proof.conjRight (Proof.conjRight scope)) rows
  have env := LeftPlan.bindingsAt x data.frame old.zero (Proof.conjLeft parts)
  have eq := mapTwo shiftSlots (mapTwo shiftSlots (Proof.conjLeft env) (Proof.refl (shift q)))
    (Proof.refl (offset v))
  have packed := Env.unpack (Proof.refl (Δ := Δ) dest)
  have cmp := ObjectWalk.Reverse.flipValid (ObjectWalk.Reverse.resetRight (Proof.conjLeft packed)
    (ObjectWalk.Reverse.flipValid (ObjectWalk.Reverse.resetRight eq joint)))
  have nums := (Proof.conjRight env).eqTrans (Proof.conjRight packed).symmEq
  have call := recipientCaller (finalCaller (g := g) data parts) cmp nums
  exact resumeWith (afterCross g data full) (afterSaved g (LeftPlan.savedAt old.back.data))
    old.sites old.past clr call (existential old tag data full parts)
    (runCollection old tag data full parts) step special

def allSetReturns
    (step : ∀ {F G : Formula n}, Full.Next (G :: F :: Δ) driver (withSets Regular.Gate.code)
      p (.unary .succ i) R)
    (trigger : ∀ {F G : Formula n}, Full.Handler (G :: F :: Δ) driver (withSets Regular.Gate.code)
      p (.unary .succ i) R) :
    Minimum.Reply.SetReturns Δ driver p i R := by
  refine insertionReturns ?_ step trigger
  intro F labels tape g s log stack trees t r arg out back clr full _ tag parts
  exact fun data slot => continueCollection back clr full tag parts data slot step trigger

end Seal.Back
end Ledger
end Depth
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
