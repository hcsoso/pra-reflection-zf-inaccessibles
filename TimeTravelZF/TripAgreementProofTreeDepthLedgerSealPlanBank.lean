import TimeTravelZF.TripAgreementProofTreeDepthLedgerSealPlanDown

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

def newBank (old : Proof Δ (Store.state N p s log stack trees w ctx xs ann refs ms cs))
    (ok : Proof Δ (active labels tape N p s log stack trees ctx xs cs))
    (g : Term n) (denied : Proof Δ (mem ctx (neg Fresh.banks))) :
    let t := pick ctx ann (neg Fresh.banks)
    let r := pick ctx refs (neg Fresh.banks)
    let out := Term.binary Path.Copy.applyCode (pick ctx cs (neg Fresh.banks)) (bankProof w (count s))
    let more := Support.Check.Origin.next (Support.Check.Origin.next tape (.numeral 3)) .one
    Proof Δ (completeAt (bankLabels labels) more N p (Multi.bankBoard N s g) log stack trees t r
      (Multi.bankArg (count s)) out) := by
  have J := Proof.conjLeft (Proof.conjLeft ok)
  have book := Joint.book J
  have sync := Ledger.State.sync book
  have first := Store.advance (Anchor.index s g) (.numeral 2) old
  have pre := draw (Anchor.index s g) (.numeral 2) ok (Store.current old)
  have post := labeledDraw (Multi.bankBase s) .zero pre (Store.current first)
    (next := bankLabels labels) (fun h => Support.Check.Origin.padKeep _ (Birth.keep _ h))
    (secondBank labels) (bankSize N g sync)
  exact finishInstance post (Store.advance (Multi.bankBase s) .zero first) denied
    (bankValid _ _ _ _ _ _)
    (Ledger.newBank old (Joint.guard J) (Joint.sound J) book g denied)
    (bankStart _ _ _ sync)
    (Physical.object (Physical.leaf (by decide) (Physical.other (by decide) (by decide) (by decide))))
    (Tree.object (Tree.leaf (by decide) (inactive (j := 1) (by decide))))

end Seal.LeftPlan
end Ledger
end Depth
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
