import TimeTravelZF.TripAgreementProofTreeDepthLedgerSealBackRegister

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

open Annotation (origin)
open Support.Check.Scope (argsOf bodyOf)
open Support.Check.Origin (Side rightHole insMatrix)

def rightTape (tape N g s t x out : Term n) :=
  let w := Annotation.frame t
  let q := rep w
  let h := argsOf w
  let f := insMatrix (bodyOf w)
  let c := copiedTree N q (Exit.key w) (Support.Check.earlier s w) h f (LeftPlan.envOf out x) x
    (lhs (rhs (lhs out)))
  Records.newTape tape N (restored N s t) (historyAfter g t)
    (locate q x) q (copiedEnv q h (lhs x)) f (yes q x) c

def writeRight (old : SpecialReturn Δ driver gate p i g s log stack trees t r arg out)
    (tag : Proof Δ (SetLog.tag t 4))
    (data : Side Δ ((source driver).budget p) s labels (sourceF r) t r (rightHole (bodyOf (Annotation.frame t))))
    (full : Proof Δ (Full.completeAt labels tape ((source driver).budget p) p s log stack trees t r arg out)) :
    let N := (source driver).budget p
    let x := Cert.sent (origin t) arg
    let q := rep (Annotation.frame t)
    Issued Δ (Support.Check.Origin.next labels (.numeral 2)) (rightTape tape N g s t x out)
      N p (drawn N g s t) log stack trees (locate q x) q (freshSeal N s t x) := by
  let w := Annotation.frame t
  let x := Cert.sent (origin t) arg
  have form := Proof.conjRight (Proof.conjRight (Proof.conjRight data.reply.frame))
  have scope := Proof.impElim (Proof.conjLeft (Proof.conjRight (Proof.conjRight form))) tag
  have env := Env.unpack (Proof.refl (Δ := Δ) (copiedEnv (rep w) (argsOf w) (lhs x)))
  exact register (historyAfter g t) (restoredArchives data.reply full)
    (Denials.prefixSlot _ _ _ _ _ _ data.reply.page.dots.before)
    data.entry (rightEdge old data full) (.conjLeft scope) (.conjLeft env) (.conjRight env)
    (rightEvidence old tag data full)

end Seal.Back
end Ledger
end Depth
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
