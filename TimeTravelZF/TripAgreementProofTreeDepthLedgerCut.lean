import TimeTravelZF.TripAgreementProofTreeDepthLedgerInvoke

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

namespace State
open Exit (neg)
variable (h₀ : Proof Δ (state labels s log trees ctx xs cs))
    (data : Proof Δ (Store.state N p s log stack trees w ctx xs ann refs ms cs))
    (guard : Proof Δ (Guard.valid N p s log stack trees))
include h₀ data guard

def cut (g f pc l : Term n) :
    let t := Annotation.token N s g pc w xs l
    let ref := Links.ref (size log) f ctx ann refs
    let log₁ := Links.add N s g f ctx pc w xs l ann refs log
    let m := Exit.markIndex N s g
    let x := Travel.denial m (.unary .succ m) (Exit.branch pc w) xs
    let z := packet t ref (Env.obj w)
    Proof Δ (state (Support.Check.Origin.next labels (.numeral 2)) (Exit.dst N s g)
      log₁ (snoc trees cs) (push (neg f) ctx) (Exit.saved N s g (Exit.branch pc w) xs)
      (push (node (header (neg f) x w z) .zero .zero) cs)) := by
  have after := plain h₀ (Anchor.index s g) (.numeral 2) guard (Store.current data)
  have archive := Stay.cut g (blankRise labels (.numeral 2)) (Store.current data)
    (Stay.current (sync h₀) (boards h₀)) (active h₀)
  exact .conjIntro (sync after) (.conjIntro (boards after) (.conjIntro
    (Saved.append f (Exit.markIndex N s g) (Birth.fresh N (Exit.start N s g)) pc l w ann refs
      (saved after) (Saved.reserve _ _ _) archive)
    (TreeCheck.add (active after) (TreeCheck.leaf (by decide)
      (TreeCheck.other (by decide) (by decide) (by decide) (by decide) (by decide))))))

end State

end Ledger
end Depth
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
