import TimeTravelZF.TripAgreementProofTreeDepthLedgerSealPlanRejoin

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
namespace Seal.LeftPlan
open Annotation (origin counter)
open Cert (sent)
variable {arg out tape bound e : Term n}

def active (labels tape N p s log stack trees ctx xs cs : Term n) :=
  Formula.conj (SetLog.readyAt labels N p s log stack trees ctx xs cs)
    (.conj (Seal.state labels tape s log trees ctx xs cs) (pages labels tape N p s log))

def Next (Δ : List (Formula n)) (driver : Program 4) (gate : Program 1) (p i : Term n) (R : Formula n) :=
  ∀ {labels tape g s x ctx pc w xs log stack trees ann refs ms cs : Term n},
    Running Δ driver gate p (.unary .succ i) g s x ctx pc w xs log stack trees ann refs ms cs →
    Proof Δ (active labels tape ((source driver).budget p) p s log stack trees ctx xs cs) → Proof Δ R

def Handler (Δ : List (Formula n)) (driver : Program 4) (gate : Program 1) (p i : Term n) (R : Formula n) :=
  ∀ {labels tape g s log stack trees t r arg out : Term n},
    SpecialReturn Δ driver gate p i g s log stack trees t r arg out →
    Proof Δ (completeAt labels tape ((source driver).budget p) p s log stack trees t r arg out) → Proof Δ R

def resolveChecked (arr : Returned Δ driver gate p i g s log stack trees t r arg out)
    (ready : Proof Δ (completeAt labels tape ((source driver).budget p) p s log stack trees t r arg out))
    (step : ∀ {F : Formula n}, Next (F :: Δ) driver gate p i R)
    (special : ∀ {F : Formula n}, Handler (F :: Δ) driver gate p i R) : Proof Δ R := by
  let l := Annotation.left t
  refine casesOf (P := .eq l .zero) (Q := nonzeroTerm l) (.impIntro (branchAssumption _)) ?_ ?_
  · exact special ⟨liftLanding _ arr.back,assumeEq,
      .impElim (PRA.under _ (.conjLeft arr.back.site)) assumeEq,
      PRA.under _ arr.safe,PRA.under _ arr.past⟩ (PRA.under _ ready)
  · have state := Proof.conjLeft ready
    have extra := Proof.conjRight ready
    have nz : Proof (nonzeroTerm l :: Δ) (nonzeroTerm l) := branchAssumption _
    have ticket := PRA.under (nonzeroTerm l) arr.ticket
    have safe := PRA.under (nonzeroTerm l) arr.safe
    have site := PRA.under (nonzeroTerm l) arr.site
    have past := PRA.under (nonzeroTerm l) arr.past
    have back := liftLanding (nonzeroTerm l) arr.back
    exact step ⟨resumeTicket ticket nz back.run,Depth.fetch safe site nz,
      safe,past,back.data,back.bindings,
      restoredBound s (.conjLeft (.conjRight ticket)) (originFetch past site nz)⟩
      (PRA.under _ (.conjIntro (.conjRight (.conjRight state)) extra))

open Support.Check (rep)

def landLeft (back : SpecialReturn Δ driver gate p i g s log stack trees t r arg out)
    (tag : Proof Δ (SetLog.tag t 3))
    (selected : Proof Δ (SetLog.applies (Links.target t r)))
    (archive : Proof Δ (pages labels tape ((source driver).budget p) p (Mixed.boardFor s t) log))
    (h : Proof Δ (SetLog.atReturn labels ((source driver).budget p) p s log stack trees t r arg out))
    (ok : Proof Δ (atHead labels tape s log trees t r arg out)) :
    let N := (source driver).budget p
    let x := sent (origin t) arg
    let e := sealOf x
    let a := note N s t tape x out
    let h := push (Match.leftMove (rep (Annotation.frame t)) e) (Mixed.traceFor g t)
    Returned Δ driver gate p (.unary .succ i) h (dst N s t tape x) log stack trees
      a (refAt (dataOf out)) (Records.savedArg e) (rebuilt N s t tape x out) ×
    Proof Δ (completeAt labels tape N p (dst N s t tape x) log stack trees
      a (refAt (dataOf out)) (Records.savedArg e) (rebuilt N s t tape x out)) := by
  have row := SetLog.fetch (Proof.conjLeft (Proof.conjRight h)) (Proof.conjLeft h) back.zero selected
  have D := row.left tag
  have guard := recover D back.zero back.back.data h ok
  have parts := SetLog.receive back.back.data h D.reply.source
  have call := caller D (Pages.lengths archive) (Pages.records archive) guard parts
  have acc := (Track.read (Proof.conjLeft call)).acc
  have checked := checkedStep back tag selected archive h ok
  have records := Pages.records archive
  have past := Proof.conjLeft (Proof.conjRight (Records.lookup records guard))
  have legal := Match.legal D records (Pages.boundTo archive) (Pages.board archive) guard
  have mid := (freeze archive h ok).trip (Pages.trip archive past (.conjRight legal))
  refine ⟨⟨landing back.sites (moveSaved _ _ _ _ _ _ (savedAt back.back.data)) call checked.1
    (.conjRight checked.2),back.sites,back.past,acc.index,
    .conjIntro (.refl _) (.conjRight acc.value)⟩,?_⟩
  exact rejoin mid acc.index (.conjIntro (.refl _) (.conjRight acc.value))
    (.conjLeft checked.2) (.conjRight checked.2)

def continueLeft (back : SpecialReturn Δ driver gate p i g s log stack trees t r arg out)
    (tag : Proof Δ (SetLog.tag t 3))
    (selected : Proof Δ (SetLog.applies (Links.target t r)))
    (archive : Proof Δ (pages labels tape ((source driver).budget p) p (Mixed.boardFor s t) log))
    (h : Proof Δ (SetLog.atReturn labels ((source driver).budget p) p s log stack trees t r arg out))
    (ok : Proof Δ (atHead labels tape s log trees t r arg out))
    (step : ∀ {F : Formula n}, Next (F :: Δ) driver gate p (.unary .succ i) R)
    (special : ∀ {F : Formula n}, Handler (F :: Δ) driver gate p (.unary .succ i) R) :
    Proof Δ R := by
  have arrived := landLeft back tag selected archive h ok
  exact resolveChecked arrived.1 arrived.2 step special

end Seal.LeftPlan
end Ledger
end Depth
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
