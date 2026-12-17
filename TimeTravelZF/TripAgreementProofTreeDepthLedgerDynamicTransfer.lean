import TimeTravelZF.TripAgreementProofTreeDepthLedgerDynamicInstance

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

namespace DynamicRows
open Cert.Retype (atPosition original)
variable {op : Program 2} {arg : Term n}

open Seal
variable {tape : Term n}

/-- The outstanding constructions have no access to a conclusion or a
continuation. They only rebuild evidence across a change of environment. -/
structure Reindexing (n : Nat) where
  lift : ∀ {Δ : List (Formula n)} (labels tape N p s log w a ctx xs cs : Term n),
    Σ op : Program 2, Σ arg : Term n, Moves Δ op arg labels tape N p s log w a ctx xs cs
  restore : ∀ {Δ : List (Formula n)} {labels tape N p s log w f b z x c : Term n},
    Proof Δ (inRange (Env.obj w) b) → Proof Δ (.eq z (Inst.result f b)) →
    Proof Δ (Context.usable N p s log w z x c) →
    Proof Δ (Inspect.ok s c) → Proof Δ (Deep.ok c) →
    Proof Δ (TreeCheck.ok labels s c) → Proof Δ (Physical.ok s c) →
    Proof Δ (Seal.Tree.ok labels tape (size tape) s c) → Proof Δ (Geometry.ok labels s c) →
    Σ out : Term n, Body Δ labels tape N p s log (Env.extended false w (.binary objectAt w b)) f x out

def recoverBody (ops : Reindexing n)
    (old : Proof Δ (Store.state N p s log stack trees w ctx xs ann refs ms cs))
    (check : Proof Δ (Full.active labels tape N p s log stack trees ctx xs cs))
    (inside : Proof Δ (inRange (Env.obj w) b)) (hit : Proof Δ (mem ctx z))
    (eq : Proof Δ (.eq z (Inst.result f b))) :
    Σ out : Term n, Body Δ labels tape N p s log (Env.extended false w (.binary objectAt w b))
      f (Exit.get ctx xs z) out := by
  have base := Proof.conjLeft (Proof.conjLeft check)
  have J := Proof.conjLeft base
  exact ops.restore inside eq (Store.lookup old hit)
    (Inspect.select (.conjRight (Joint.guard J)) hit)
    (Deep.select (.conjRight (Joint.sound J)) hit)
    (TreeCheck.select (Ledger.State.active (Joint.book J)) hit)
    (Physical.select (Physical.State.active (.conjLeft (.conjRight base))) hit)
    (Seal.Tree.select (Seal.State.active (.conjLeft (.conjRight (.conjLeft check)))) hit)
    (Geometry.select (Geometry.State.active (.conjRight (.conjRight check))) hit)

end DynamicRows
end Ledger
end Depth
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
