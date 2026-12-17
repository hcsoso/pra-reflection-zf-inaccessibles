import TimeTravelZF.TripAgreementProofTreeDepthLedgerSealBackComplete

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

open SetLog (withSets)

abbrev replayGate := withSets Regular.Gate.code

/-- One induction hypothesis, usable beneath any number of local case splits. -/
structure Successors (Δ : List (Formula n)) (driver : Program 4) (p i : Term n) (R : Formula n) where
  next : ∀ {Θ : List (Formula n)}, Embedding Δ Θ → Full.Next Θ driver replayGate p i R
  special : ∀ {Θ : List (Formula n)}, Embedding Δ Θ → Full.Handler Θ driver replayGate p i R

def specialStep (ih : Successors Δ driver p (.unary .succ i) R)
    {Θ : List (Formula n)} (e : Embedding Δ Θ) :
    Full.Handler Θ driver replayGate p i R := by
  refine Minimum.Reply.specialCases ?_ (fun {_ _} => ih.next (.skip _ (.skip _ e)))
    (fun {_ _} => ih.special (.skip _ (.skip _ e)))
  intro F
  exact allSetReturns (fun {_ _} => ih.next (.skip _ (.skip _ (.skip _ e))))
    (fun {_ _} => ih.special (.skip _ (.skip _ (.skip _ e))))

def quotedStep (ih : Successors Δ driver p i R)
    {Θ : List (Formula n)} (e : Embedding Δ Θ)
    (old : Running Θ driver replayGate p i g s x ctx pc w xs log stack trees ann refs ms cs)
    (clr : Proof Θ (Clear.state s log))
    (active : Proof Θ (Full.active labels tape ((source driver).budget p) p s log stack trees ctx xs cs))
    (legacy : Proof Θ (.imp (provesAt Replace.scanner x ctx) R)) : Proof Θ R :=
  Minimum.Build.quoted clr old active legacy
    (fun {_} => ih.next (.skip _ e))
    (fun {_ _} => ih.next (.skip _ (.skip _ e)))
    (fun {_ _} => ih.special (.skip _ (.skip _ e)))
    (fun {_ _ _} => ih.next (.skip _ (.skip _ (.skip _ e))))
    (fun {_ _ _} => ih.special (.skip _ (.skip _ (.skip _ e))))

def Legacy (Δ : List (Formula n)) (driver : Program 4) (p i : Term n) (R : Formula n) :=
  ∀ {Θ : List (Formula n)}, Embedding Δ Θ →
    ∀ {labels tape g s x ctx pc w xs log stack trees ann refs ms cs : Term n},
      Running Θ driver replayGate p i g s x ctx pc w xs log stack trees ann refs ms cs →
      Proof Θ (Clear.state s log) →
      Proof Θ (Full.active labels tape ((source driver).budget p) p s log stack trees ctx xs cs) →
      Proof Θ (.imp (provesAt Replace.scanner x ctx) R)

/-- At index i the ordinary continuation starts at i+1, while a special
return starts at i. Both therefore use the same successor hypothesis. -/
def descend (ih : Successors Δ driver p (.unary .succ i) R)
    (legacy : Legacy Δ driver p (.unary .succ i) R) : Successors Δ driver p i R where
  special := fun e => specialStep ih e
  next := by
    intro Θ e labels tape g s x ctx pc w xs log stack trees ann refs ms cs old clr active
    exact quotedStep ih e old clr active (legacy e old clr active)

end Seal.Back
end Ledger
end Depth
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
