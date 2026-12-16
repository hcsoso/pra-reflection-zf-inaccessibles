import TimeTravelZF.TripAgreementProofTreeDepthLedgerSetRead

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

namespace SetLog
open Support (clock)
open Support.Check (which)
open Support.Check.Origin (leftHole rightHole colHole insertionTape collectionTape)
open TriggerDraw

def withSets (fallback : Program 1) := withMinimum (choose fallback)

def readyAt (labels N p s log stack trees ctx xs cs : Term n) :=
  Formula.conj (checks labels N p s log stack trees ctx xs cs)
    (.conj (Physical.state s log trees ctx xs cs) (valid N s labels log))

def start (N p : Term n) :
    Proof Δ (readyAt seedLabels N p (Anchor.initial N) .zero .zero .zero .zero .zero .zero) :=
  .conjIntro (Ledger.initial N p) (.conjIntro (Physical.start N) (initial _ _ _))

def Next (Δ : List (Formula n)) (driver : Program 4) (gate : Program 1) (p i : Term n) (R : Formula n) :=
  ∀ {labels g s x ctx pc w xs log stack trees ann refs ms cs : Term n},
    Running Δ driver gate p (.unary .succ i) g s x ctx pc w xs log stack trees ann refs ms cs →
    Proof Δ (readyAt labels ((source driver).budget p) p s log stack trees ctx xs cs) → Proof Δ R

def atReturn (labels N p s log stack trees t r arg out : Term n) :=
  Formula.conj (pointsTo log (size log) (sourceF r) t r)
    (.conj (valid N s labels log)
      (readyAt labels N p (Mixed.boardFor s t) log stack trees (push (sourceF r) (Links.context r))
        (shifted arg (origin t) (Annotation.deps t)) (push out (Env.get trees (Links.number r)))))

def Handler (Δ : List (Formula n)) (driver : Program 4) (gate : Program 1) (p i : Term n) (R : Formula n) :=
  ∀ {labels g s log stack trees t r arg out : Term n},
    SpecialReturn Δ driver gate p i g s log stack trees t r arg out →
    Proof Δ (atReturn labels ((source driver).budget p) p s log stack trees t r arg out) → Proof Δ R

def continueAt {arg : Term n}
    (safe : Proof Δ (Minimum.Build.destinations gate log))
    (rows : Proof Δ (Store.state ((source driver).budget p) p s log stack trees w ctx xs ann refs ms cs))
    (denied : Proof Δ (mem ctx (neg f)))
    (data : Proof Δ (TriggerDraw.returned labels ((source driver).budget p) p s log stack trees ctx ann refs cs f arg c))
    (book : Proof Δ (valid ((source driver).budget p) s labels log))
    (run : let t := pick ctx ann (neg f)
      Synced Δ driver p (.unary .succ i) (Mixed.traceFor g t) (Mixed.boardFor s t) (Mixed.nextFor t arg))
    (step : ∀ {F : Formula n}, Next (F :: Δ) driver gate p i R)
    (handler : ∀ {F : Formula n}, Handler (F :: Δ) driver gate p i R) : Proof Δ R := by
  let t := pick ctx ann (neg f)
  let r := pick ctx refs (neg f)
  let out := Term.binary Path.Copy.applyCode (pick ctx cs (neg f)) c
  have sites := Proof.conjLeft safe
  have past := Proof.conjRight safe
  have path := Store.route (Proof.conjLeft sites) rows denied
  have back := Store.land rows denied path run (Proof.conjLeft (Proof.conjLeft data))
  have dst : Proof Δ (readyAt labels ((source driver).budget p) p (Mixed.boardFor s t)
      log stack trees (push (sourceF r) (Links.context r)) (shifted arg (origin t) (Annotation.deps t))
      (push out (Env.get trees (Links.number r)))) :=
    .conjIntro (.conjRight (.conjLeft data)) (.conjIntro (.conjRight data) (trip _ _ _ _ _ _ book))
  refine casesOf (P := .eq (Annotation.left t) .zero) (Q := nonzeroTerm (Annotation.left t))
    (.impIntro (branchAssumption _)) ?_ ?_
  · exact handler (labels := labels) ⟨liftLanding _ back,assumeEq,
      .impElim (PRA.under _ (.conjLeft back.site)) assumeEq,
      PRA.under _ sites,PRA.under _ past⟩
      (PRA.under _ (.conjIntro (selected rows denied) (.conjIntro book dst)))
  · exact step (labels := labels) (resumeAfter (PRA.under _ sites) (PRA.under _ past)
      (PRA.under _ rows) (PRA.under _ denied) (liftLanding _ back) (branchAssumption _))
      (PRA.under _ dst)

end SetLog
end Ledger
end Depth
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
