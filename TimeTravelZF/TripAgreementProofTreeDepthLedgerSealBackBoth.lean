import TimeTravelZF.TripAgreementProofTreeDepthLedgerSealBackEvidence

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
open Support.Check.Origin (Side Answer rightHole insMatrix colHole colMatrix)

def rightEvidence (old : SpecialReturn Δ driver gate p i g s log stack trees t r arg out)
    (tag : Proof Δ (SetLog.tag t 4))
    (data : Side Δ ((source driver).budget p) s labels (sourceF r) t r (rightHole (bodyOf (Annotation.frame t))))
    (full : Proof Δ (Full.completeAt labels tape ((source driver).budget p) p s log stack trees t r arg out)) :
    let N := (source driver).budget p
    let w := Annotation.frame t
    let q := rep w
    let h := argsOf w
    let x := Cert.sent (origin t) arg
    let f := insMatrix (bodyOf w)
    Proof Δ (evidenceAt labels tape N p (restored N s t) log (copiedEnv q h (lhs x)) f (yes q x)
      (copiedTree N q (Exit.key w) (Support.Check.earlier s w) h f (LeftPlan.envOf out x) x
        (lhs (rhs (lhs out))))) :=
  completeMiddle data.reply.page.dots (LeftPlan.Pages.board (.conjRight (.conjRight (.conjLeft full))))
    data.reply.paid (rightInvariant old tag data full)
    (.conjRight (children old.back.data full data.reply.source))

def collectionEvidence (old : SpecialReturn Δ driver gate p i g s log stack trees t r arg out)
    (tag : Proof Δ (SetLog.tag t 5))
    (data : Answer Δ ((source driver).budget p) s (sourceF r) t r
      (colHole (fst (bodyOf (Annotation.frame t))) (snd (bodyOf (Annotation.frame t))))
      (snd (bodyOf (Annotation.frame t))) .one)
    (full : Proof Δ (Full.completeAt labels tape ((source driver).budget p) p s log stack trees t r arg out)) :
    let N := (source driver).budget p
    let w := Annotation.frame t
    let q := rep w
    let h := argsOf w
    let x := Cert.sent (origin t) arg
    let f := tagTerm 10 (colMatrix (snd (bodyOf w)))
    Proof Δ (evidenceAt labels tape N p (restored N s t) log (copiedEnv q h (lhs x)) f (yes q x)
      (copiedTree N q (Exit.key w) (Support.Check.earlier s w) h f (LeftPlan.envOf out x) x
        (lhs (rhs (lhs out))))) :=
  completeMiddle data.page.dots (LeftPlan.Pages.board (.conjRight (.conjRight (.conjLeft full))))
    data.paid (collectionInvariant old tag data full)
    (.conjRight (children old.back.data full data.source))

end Seal.Back
end Ledger
end Depth
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
