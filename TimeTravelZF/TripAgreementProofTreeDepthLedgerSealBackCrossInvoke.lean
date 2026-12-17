import TimeTravelZF.TripAgreementProofTreeDepthLedgerSealBackCrossCaller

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
open Support.Check.Origin (Answer colHole)
open Support.Check.Scope (bodyOf)

def afterSaved (g : Term n)
    (old : Proof Δ (LeftPlan.saved N p (Mixed.boardFor s t) log stack trees)) :
    Proof Δ (LeftPlan.saved N p (finalBoard N g s t) log stack trees) :=
  LeftPlan.moveSaved _ _ _ _ _ _ (drawSaved _ _ (LeftPlan.moveSaved _ _ _ _ _ _ old))

def runCollection (old : SpecialReturn Δ driver gate p i g s log stack trees t r arg out)
    (tag : Proof Δ (SetLog.tag t 5))
    (data : Answer Δ ((source driver).budget p) s (sourceF r) t r
      (colHole (fst (bodyOf (Annotation.frame t))) (snd (bodyOf (Annotation.frame t))))
      (snd (bodyOf (Annotation.frame t))) .one)
    (full : Proof Δ (Full.completeAt labels tape ((source driver).budget p) p s log stack trees t r arg out))
    (parts : Proof Δ (SetLog.parts labels ((source driver).budget p) p s log t arg out 5)) :
    let N := (source driver).budget p
    let x := Cert.sent (origin t) arg
    let q := rep (Annotation.frame t)
    let u := crossNote N g s t out
    Synced Δ driver p (.unary .succ (.unary .succ i)) (Mixed.traceFor (lastHistory N g s t) u)
      (Mixed.boardFor (finalBoard N g s t) u)
      (Exit.next (tableAt p) (Mixed.frameFor u) (Annotation.deps u)
        (collected (restored N s t) q x) (origin u)) := by
  let N := (source driver).budget p
  let x := Cert.sent (origin t) arg
  let q := rep (Annotation.frame t)
  let v := restored N s t
  have board := LeftPlan.Pages.board (Proof.conjRight (Proof.conjRight (Proof.conjLeft full)))
  have run := Minimum.Reply.recodeSpecial old
  have start := Proof.conjLeft (Proof.conjRight run.state)
  have first := legal data.page.dots (extendBound data.paid (Denials.positive _)) board
  have play := playCross data start board
  have ticket := Track.currentTicket (finalCaller (g := g) data parts)
  have ret := Denials.useLive (Proof.conjRight (Proof.conjRight (Proof.conjRight ticket)))
  have plan := emit5 p (Mixed.traceFor g t) x (Annotation.deps t) (.conjLeft old.guard) tag (.conjLeft first)
  have swap := mapTwo .pairCode (Proof.refl (push (cross v q) (batch q (seedAt N g s t))))
    (mapTwo .pairCode (Proof.conjLeft ticket) (.refl (collected v q x)))
  exact Multi.finish run play ret (plan.eqTrans (mapThree afterCode (.refl _) (.refl _) swap))

def finalEnv (s q y : Term n) :=
  localEnv y (Travel.shift (Travel.shift (Env.obj y) (shift q)) (offset s))

def finishCollection (old : SpecialReturn Δ driver gate p i g s log stack trees t r arg out)
    (clr : Proof Δ (Clear.archive log))
    (full : Proof Δ (Full.completeAt labels tape ((source driver).budget p) p s log stack trees t r arg out))
    (tag : Proof Δ (SetLog.tag t 5))
    (parts : Proof Δ (SetLog.parts labels ((source driver).budget p) p s log t arg out 5))
    (data : Answer Δ ((source driver).budget p) s (sourceF r) t r
      (colHole (fst (bodyOf (Annotation.frame t))) (snd (bodyOf (Annotation.frame t))))
      (snd (bodyOf (Annotation.frame t))) .one)
    (answer : let N := (source driver).budget p
              let x := Cert.sent (origin t) arg
              let w := Annotation.frame t
              let q := rep w
              let v := restored N s t
              Proof Δ (evidenceAt (blank labels) (blank tape) N p (finalBoard N g s t) log
                (finalEnv v q (LeftPlan.envOf out x)) (crossTarget w) (collected v q x) c))
    (step : ∀ {F : Formula n}, Full.Next (F :: Δ) driver gate p (.unary .succ i) R)
    (special : ∀ {F : Formula n}, Full.Handler (F :: Δ) driver gate p (.unary .succ i) R) :
    Proof Δ R :=
  resumeWith (afterCross g data full) (afterSaved g (LeftPlan.savedAt old.back.data))
    old.sites old.past clr (localCaller (finalCaller (g := g) data parts)) answer
    (runCollection old tag data full parts) step special

end Seal.Back
end Ledger
end Depth
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
