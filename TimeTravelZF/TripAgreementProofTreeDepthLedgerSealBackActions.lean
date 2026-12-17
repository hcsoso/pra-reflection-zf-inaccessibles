import TimeTravelZF.TripAgreementProofTreeDepthLedgerSealBackTest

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

abbrev Outputs (Δ : List (Formula n)) (driver : Program 4) (p i : Term n) :=
  Candidates (accepts driver p i) Δ

def emitRun (old : Running Δ driver replayGate p (.unary .succ i) g s x ctx pc w xs log stack trees ann refs ms cs)
    (clr : Proof Δ (Clear.state s log))
    (active : Proof Δ (Full.active labels tape ((source driver).budget p) p s log stack trees ctx xs cs)) :
    Outputs Δ driver p i :=
  Candidates.emit _ (ordinaryHit (save old clr active))

def emitReturn (old : SpecialReturn Δ driver replayGate p i g s log stack trees t r arg out)
    (clr : Proof Δ (Clear.archive log))
    (complete : Proof Δ (Full.completeAt labels tape ((source driver).budget p) p s log stack trees t r arg out)) :
    Outputs Δ driver p i :=
  Candidates.emit _ (returnHit (park old clr complete))

/-- The only remaining data for this reduction are finite alternatives
for a single ordinary step and a single pending return. No bound on
a multi-step computation is assumed. -/
structure Actions (driver : Program 4) where
  run : ∀ {n : Nat} {Δ : List (Formula n)}
    {p i labels tape g s x ctx pc w xs log stack trees ann refs ms cs : Term n},
    Running Δ driver replayGate p i g s x ctx pc w xs log stack trees ann refs ms cs →
    Proof Δ (Clear.state s log) →
    Proof Δ (Full.active labels tape ((source driver).budget p) p s log stack trees ctx xs cs) →
    Outputs Δ driver p i
  special : ∀ {n : Nat} {Δ : List (Formula n)} {p i labels tape g s log stack trees t r arg out : Term n},
    SpecialReturn Δ driver replayGate p i g s log stack trees t r arg out →
    Proof Δ (Clear.archive log) →
    Proof Δ (Full.completeAt labels tape ((source driver).budget p) p s log stack trees t r arg out) →
    Outputs Δ driver p (.unary .succ i)

namespace Actions
variable (A : Actions driver)
include A

def seed (ok : Proof Δ (.eq (.unary refuteZF p) .one)) : Outputs Δ driver p .zero :=
  A.run (initialRun driver ok) (Clear.seed _) (Full.initial _ _)

def advance (h : Proof Δ (accepts driver p i z)) : Outputs Δ driver p (.unary .succ i) := by
  have raw := take h
  let P := ordinaryTag z
  refine Candidates.branch (P := P) (Q := P.neg) (.impIntro (.logical (.premise .zero))) ?_ ?_
  · have state := Run.normalize (Proof.impElim (PRA.under P (Proof.conjLeft raw)) assumeEq)
    exact A.run (Ledger.decode (.conjLeft state)) (.conjLeft (.conjRight state)) (.conjRight (.conjRight state))
  · have state := Return.normalize (Proof.impElim (PRA.under P.neg (Proof.conjRight raw)) (.logical (.premise .zero)))
    exact A.special (Ledger.decodeSpecial (.conjLeft state)) (.conjLeft (.conjRight state))
      (.conjRight (.conjRight state))

def selection : Selection driver (test driver) where
  seed := A.seed assumeEq
  update := A.advance assumeEq
  legal := legal

noncomputable def prefixes : Proof [] (A.selection.machine.data driver).allFrames :=
  (A.selection.machine.data driver).finitePrefixes A.selection.progress

noncomputable def consistency : WithStop (onHistories boardMoves.legal) conZF :=
  A.selection.consistency

end Actions

end Uniform
end Seal.Back
end Ledger
end Depth
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
