import TimeTravelZF.TripAgreementProofTreeDepthLedgerSealPlanContinue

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

def initial (N p : Term n) :
    Proof Δ (active seedLabels seedLabels N p (Anchor.initial N) .zero .zero .zero .zero .zero .zero) :=
  .conjIntro (SetLog.start N p) (.conjIntro (Seal.start N) (seed N p))

def restrict (old : Proof Δ (active labels tape N p s log stack trees ctx xs cs))
    (sub : Proof Δ (Travel.sub h ctx)) :
    Proof Δ (active labels tape N p s log stack trees h (Reindex.subset ctx h xs)
      (Reindex.subset ctx h cs)) := by
  have A := Proof.conjLeft old
  have B := Proof.conjRight A
  have C := Proof.conjRight old
  exact .conjIntro (.conjIntro (Joint.restrict (.conjLeft A) sub)
    (.conjIntro (Physical.State.restrict (.conjLeft B) sub) (.conjRight B)))
    (.conjIntro (Seal.State.restrict (.conjLeft C) sub) (.conjRight C))

def draw (x k : Term n) (old : Proof Δ (active labels tape N p s log stack trees ctx xs cs))
    (rows : Proof Δ (Context.checks N p s log w ctx xs cs)) :
    let amount := Term.unary .succ k
    Proof Δ (active (Support.Check.Origin.next labels amount) (Support.Check.Origin.next tape amount)
      N p (output N s x amount) log stack trees ctx xs cs) := by
  have A := Proof.conjLeft old
  have B := Proof.conjRight A
  have C := Proof.conjRight old
  have J := Proof.conjLeft A
  have G := Proof.conjLeft (Joint.guard J)
  exact .conjIntro (.conjIntro (Joint.advance J _ _ rows)
    (.conjIntro (Physical.State.advance (.conjLeft B) _ _ G rows)
      (SetLog.draw _ _ (blankDraw _ _) (.conjRight B))))
    (.conjIntro (Seal.State.plain (.conjLeft C) (Joint.book J) G _ _ rows)
      (Pages.plain (.conjRight C) _ _))

def keep (old : Running Δ driver gate p i g s (unaryCell 1 h ctx l) ctx pc w xs
    log stack trees ann refs ms cs)
    (ok : Proof Δ (active labels tape ((source driver).budget p) p s log stack trees ctx xs cs))
    (sub : Proof Δ (Travel.sub h ctx)) (child : Proof Δ (Depth.ready l h w))
    (step : Next Δ driver gate p i R) : Proof Δ R :=
  step (old.keep sub child) (draw (Anchor.index s g) .zero (restrict ok sub)
    (Store.current (Store.atRestriction old.data sub)))

end Seal.LeftPlan
end Ledger
end Depth
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
