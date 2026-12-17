import TimeTravelZF.TripAgreementProofTreeDepthLedgerSealBackRebuild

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

def rightProof (old : SpecialReturn Δ driver gate p i g s log stack trees t r arg out)
    (tag : Proof Δ (SetLog.tag t 4))
    (data : Side Δ ((source driver).budget p) s labels (sourceF r) t r (rightHole (bodyOf (Annotation.frame t))))
    (full : Proof Δ (Full.completeAt labels tape ((source driver).budget p) p s log stack trees t r arg out)) :
    let N := (source driver).budget p
    let w := Annotation.frame t
    let q := rep w
    let h := argsOf w
    let x := Cert.sent (origin t) arg
    let f := insMatrix (bodyOf w)
    Proof Δ (valid N p (restored N s t) log (copiedEnv q h (lhs x)) f (yes q x)
      (copiedTree N q (Exit.key w) (Support.Check.earlier s w) h f (LeftPlan.envOf out x) x
        (lhs (rhs (lhs out))))) :=
  rebuildMiddle data.reply.page.dots (LeftPlan.Pages.board (.conjRight (.conjRight (.conjLeft full))))
    data.reply.paid (rightInvariant old tag data full)

def collectionInvariant (old : SpecialReturn Δ driver gate p i g s log stack trees t r arg out)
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
    Proof Δ (invariantAt N p (Mixed.boardFor s t) log (colHole (fst (bodyOf w)) (snd (bodyOf w)))
      (indexNote N q (Exit.key w) (Support.Check.earlier s w)) (push .zero (push q h))
      (copiedEnv q h (lhs x)) (push (lhs x) (push q h)) (LeftPlan.envOf out x) f f
      (lhs (rhs (rhs x))) (lhs (rhs (lhs out)))) := by
  let x := Cert.sent (origin t) arg
  let q := rep (Annotation.frame t)
  have board := LeftPlan.Pages.board (Proof.conjRight (Proof.conjRight (Proof.conjLeft full)))
  have shape := data.frame
  have form := Proof.conjRight (Proof.conjRight (Proof.conjRight shape))
  have scope := Proof.impElim (Proof.conjRight (Proof.conjRight (Proof.conjRight form))) tag
  have early := Env.enlarge (Proof.conjLeft scope) (Transfer.predBound q)
  have all := Env.enlarge (inputsLive early) (inside data.page.dots.now)
  have split := PairRange.nonempty (Proof.conjLeft shape)
  have rows := selfRows board (show Proof Δ (Env.live (count (Mixed.boardFor s t)) (Env.obj (Annotation.frame t))) from
    replaceBound (.refl _) (mapOne .succ (Env.peakMap split)) all)
  have parts := SetLog.receive old.back.data (Proof.conjLeft (Proof.conjLeft full)) data.source
  have env := LeftPlan.bindingsAt x shape old.zero (Proof.conjLeft parts)
  have wit := Proof.conjLeft (Proof.conjRight (Proof.conjRight parts))
  have complete := (ObjectWalk.Scoped.colPresentation shape tag).check rows
  have opened := ObjectWalk.Joint.enter complete wit
  have mid := Proof.conjLeft (ObjectWalk.Joint.both (Proof.conjRight (ObjectWalk.Joint.both opened)))
  have norm := mapTwo .nodeCode (Proof.refl (lhs x)) split
  have joint := ObjectWalk.Reverse.resetRight ((Proof.conjLeft env).eqTrans norm)
    (ObjectWalk.Reverse.flipValid (ObjectWalk.Reverse.resetRight norm mid))
  have pos := Proof.conjRight (children old.back.data full data.source)
  exact middleInvariant data.page.dots board early (.conjRight env) joint (.conjLeft (.conjLeft pos))

def collectionProof (old : SpecialReturn Δ driver gate p i g s log stack trees t r arg out)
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
    Proof Δ (valid N p (restored N s t) log (copiedEnv q h (lhs x)) f (yes q x)
      (copiedTree N q (Exit.key w) (Support.Check.earlier s w) h f (LeftPlan.envOf out x) x
        (lhs (rhs (lhs out))))) :=
  rebuildMiddle data.page.dots (LeftPlan.Pages.board (.conjRight (.conjRight (.conjLeft full))))
    data.paid (collectionInvariant old tag data full)

end Seal.Back
end Ledger
end Depth
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
