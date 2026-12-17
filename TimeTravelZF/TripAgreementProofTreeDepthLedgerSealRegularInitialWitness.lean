import TimeTravelZF.TripAgreementProofTreeDepthLedgerSealRegularWitness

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

namespace Seal.Regular
open TriggerDraw

open Track.Batch (noteAt refAt)
variable {tape m ann₀ refs₀ ms₀ cs₀ : Term n}

open SetLog (withSets)

def initialWitness (I : Nat)
    (old : Running Δ driver (withSets Gate.code) p j g s (Funding.terminal 20 (pair i (.numeral I)) ctx)
      ctx pc w xs log stack trees ann refs ms cs)
    (active : Proof Δ (Full.active labels tape ((source driver).budget p) p s log stack trees ctx xs cs))
    (range : Proof Δ (Inputs.inRange (Env.obj w) (.numeral I)))
    (hit : Proof Δ (mem ctx (joinCode 1 i (.numeral I))))
    (reg : let a := Term.numeral (n := n) I
      Proof Δ (registered labels tape ((source driver).budget p) p g s (Facts.pt w a) (Facts.pt w i)
        (Exit.get ctx xs (neg (target a))) (Exit.get ctx xs (joinCode 1 i a))
        log stack trees w ctx xs ann refs ms cs b)) :
    let N := (source driver).budget p
    let a := Term.numeral (n := n) I
    let y := Facts.pt w i
    let d := Exit.get ctx xs (neg (target a))
    let m := Exit.get ctx xs (joinCode 1 i a)
    let l := insertedLog N g s (Facts.pt w a) y d m log b (memberTree (Facts.pt w a) y m)
    Entry Δ (Snapshot.endLabels labels s) (Snapshot.endLabels tape s) N p (offered N g s y) l
      w (target a) (argument s (Facts.pt w a) y d m) (witnessTree N g s w a y d m log b) := by
  have ok := Proof.conjLeft (Proof.conjRight old.run.site.sync.state)
  have pos := positiveOf (withinPrev (Funding.enough old.run.funds.localBound))
  have pinState := pinBlock (Facts.pt w i) ok pos (.conjIntro old.data active)
  have final := Proof.conjRight (Proof.conjRight reg)
  have J := Proof.conjLeft (Proof.conjLeft (Proof.conjLeft (Proof.conjRight final)))
  have e := Evidence.selected final hit
  exact issue I p _ log b ok pos (withinPrev (large _ _)) range
    (Evidence.selected pinState hit).edge (Joint.diag J (.conjLeft e.edge)) e

end Seal.Regular
end Ledger
end Depth
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
