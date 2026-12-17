import TimeTravelZF.TripAgreementProofTreeDepthLedgerSealTapeIssue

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

namespace Seal.Full
open Annotation (origin counter)
open Cert (sent)
variable {arg out tape bound e : Term n}

def active (labels tape N p s log stack trees ctx xs cs : Term n) :=
  Formula.conj (LeftPlan.active labels tape N p s log stack trees ctx xs cs)
    (.conj (TapeGeometry.valid labels tape s) (Geometry.state labels s log trees ctx xs cs))

def sourceLive (N s t r : Term n) :=
  Denials.live N s (Annotation.keyDot t) (Annotation.markDot t) (origin t)
    (Annotation.keyData t) (Annotation.markData t) (Annotation.page t) (Annotation.pivot t) (sourceF r)

def liveAt (data : Proof Δ (Store.state N p s log stack trees w ctx xs ann refs ms cs))
    (denied : Proof Δ (mem ctx (neg f))) :
    Proof Δ (sourceLive N s (pick ctx ann (neg f)) (pick ctx refs (neg f))) := by
  have call := Track.fromPending (Track.Batch.selectedCall (Proof.conjRight (Proof.conjLeft data)) denied)
  have ticket := (Track.read (Proof.conjLeft call)).acc.value
  exact .conjRight (.conjRight (.conjRight ticket))

def completeAt (labels tape N p s log stack trees t r arg out : Term n) :=
  Formula.conj (LeftPlan.completeAt labels tape N p s log stack trees t r arg out)
    (.conj (sourceLive N s t r) (.conj (TapeGeometry.valid labels tape (Mixed.boardFor s t))
      (Geometry.state labels (Mixed.boardFor s t) log trees
      (push (sourceF r) (Links.context r)) (push (sent (origin t) arg) (Annotation.deps t))
      (push out (Env.get trees (Links.number r))))))

def Next (Δ : List (Formula n)) (driver : Program 4) (gate : Program 1) (p i : Term n) (R : Formula n) :=
  ∀ {labels tape g s x ctx pc w xs log stack trees ann refs ms cs : Term n},
    Running Δ driver gate p (.unary .succ i) g s x ctx pc w xs log stack trees ann refs ms cs →
    Proof Δ (Clear.state s log) →
    Proof Δ (active labels tape ((source driver).budget p) p s log stack trees ctx xs cs) → Proof Δ R

def Handler (Δ : List (Formula n)) (driver : Program 4) (gate : Program 1) (p i : Term n) (R : Formula n) :=
  ∀ {labels tape g s log stack trees t r arg out : Term n},
    SpecialReturn Δ driver gate p i g s log stack trees t r arg out →
    Proof Δ (Clear.archive log) →
    Proof Δ (completeAt labels tape ((source driver).budget p) p s log stack trees t r arg out) → Proof Δ R

def initial (N p : Term n) :
    Proof Δ (active seedLabels seedLabels N p (Anchor.initial N) .zero .zero .zero .zero .zero .zero) :=
  .conjIntro (LeftPlan.initial N p) (.conjIntro (TapeGeometry.initial N) (Geometry.start N))

def restrict (old : Proof Δ (active labels tape N p s log stack trees ctx xs cs))
    (sub : Proof Δ (Travel.sub h ctx)) :
    Proof Δ (active labels tape N p s log stack trees h (Reindex.subset ctx h xs)
      (Reindex.subset ctx h cs)) := by
  exact .conjIntro (LeftPlan.restrict (.conjLeft old) sub)
    (.conjIntro (.conjLeft (.conjRight old)) (Geometry.State.restrict (.conjRight (.conjRight old)) sub))

def advanceTape (k : Term n) (E : Extends (rise labels) (rise next))
    (old : Proof Δ (active labels tape N p s log stack trees ctx xs cs)) :
    Proof Δ (TapeGeometry.valid next (Support.Check.Origin.next tape k) t) := by
  have pages := Proof.conjRight (Proof.conjRight (Proof.conjLeft old))
  exact TapeGeometry.advance k E (.conjLeft pages) (LeftPlan.Pages.board pages)
    (LeftPlan.Pages.records pages) (.conjLeft (.conjRight old))

def returnTape (old : Proof Δ (active labels tape N p s log stack trees ctx xs cs)) :
    Proof Δ (TapeGeometry.valid labels tape t) := by
  have pages := Proof.conjRight (Proof.conjRight (Proof.conjLeft old))
  exact TapeGeometry.evolve (fun h => h) (.conjLeft pages) (LeftPlan.Pages.board pages)
    (LeftPlan.Pages.records pages) (.conjLeft (.conjRight old))

def draw (x k : Term n) (old : Proof Δ (active labels tape N p s log stack trees ctx xs cs))
    (rows : Proof Δ (Context.checks N p s log w ctx xs cs)) :
    let amount := Term.unary .succ k
    Proof Δ (active (Support.Check.Origin.next labels amount) (Support.Check.Origin.next tape amount)
      N p (output N s x amount) log stack trees ctx xs cs) := by
  have J := Proof.conjLeft (Proof.conjLeft (Proof.conjLeft old))
  exact .conjIntro (LeftPlan.draw x k (.conjLeft old) rows)
    (.conjIntro (advanceTape _ (blankRise _ _) old)
      (Geometry.State.plain (.conjRight (.conjRight old)) (Joint.book J) (.conjLeft (Joint.guard J)) _ _ rows))

def keep (clr : Proof Δ (Clear.state s log)) (old : Running Δ driver gate p i g s (unaryCell 1 h ctx l) ctx pc w xs
    log stack trees ann refs ms cs)
    (ok : Proof Δ (active labels tape ((source driver).budget p) p s log stack trees ctx xs cs))
    (sub : Proof Δ (Travel.sub h ctx)) (child : Proof Δ (Depth.ready l h w))
    (step : Next Δ driver gate p i R) : Proof Δ R :=
  step (old.keep sub child) (Clear.draw _ _ _ clr (Funding.enough old.run.funds.localBound))
    (draw (Anchor.index s g) .zero (restrict ok sub)
    (Store.current (Store.atRestriction old.data sub)))

end Seal.Full
end Ledger
end Depth
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
