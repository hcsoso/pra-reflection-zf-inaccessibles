import TimeTravelZF.TripAgreementProofTreeDepthLedgerSealBackMiddle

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

def selfRows (board : Proof Δ (Color.Checked.state s)) (early : Proof Δ (Env.live (count s) h)) :
    Proof Δ (Rows.done s h h h) := by
  refine Inputs.build (.refl _) (.refl _) (.impIntro ?_)
  let i := Inputs.witness (Inputs.inspect (Rows.test false)) (size h)
    (Inputs.bundle (Rows.positions s .zero .zero .zero) h h h)
  let P := Inputs.inRange h i
  exact Rows.encode (Color.Checked.read (PRA.under P (Proof.conjRight board))
    (Env.everyIndex (PRA.under P early) i))

def copiedTree (N q k u h f y x c : Term n) :=
  Path.Copy.rebuildAt (indexNote N q k u) (copiedEnv q h (lhs x)) f (lhs (rhs (rhs x))) c
    (push .zero (push q h)) (push (lhs x) (push q h)) y f

def rebuildMiddle (src : Support.Evidence Δ N s q k b u)
    (board : Proof Δ (Color.Checked.state s))
    (paid : Proof Δ (Internal.lower N (required (tagTerm 10 (targetJoin a (targetJoin f d))))))
    (inv : Proof Δ (invariantAt N p s log (tagTerm 10 (targetJoin a (targetJoin f d)))
      (indexNote N q k u) (push .zero (push q h)) (copiedEnv q h (lhs x)) (push (lhs x) (push q h))
      y f f (lhs (rhs (rhs x))) c)) :
    Proof Δ (valid N p (destination N s q k u) log (copiedEnv q h (lhs x)) f
      (yes q x) (copiedTree N q k u h f y x c)) := by
  have ok := Path.Copy.rebuildValid inv (permit src (Color.Checked.read (.conjRight board)) paid)
  have rel := ProofTree.relabel (.refl _) (.refl _) (indexYes _ _ _ _ _) ok
  have cfg := mapTwo .pairCode (Proof.refl (Δ := Δ) N) (mapTwo .pairCode (Proof.refl p)
    (mapTwo .pairCode (indexBoard N s q k u).symmEq (Proof.refl log)))
  exact .conjIntro (.conjLeft rel) ((mapTwo (paramCourse ProofTree.step) (.refl _) cfg).eqTrans (.conjRight rel))

def rightInvariant (old : SpecialReturn Δ driver gate p i g s log stack trees t r arg out)
    (tag : Proof Δ (SetLog.tag t 4))
    (data : Side Δ ((source driver).budget p) s labels (sourceF r) t r (rightHole (bodyOf (Annotation.frame t))))
    (full : Proof Δ (Full.completeAt labels tape ((source driver).budget p) p s log stack trees t r arg out)) :
    let N := (source driver).budget p
    let w := Annotation.frame t
    let q := rep w
    let h := argsOf w
    let x := Cert.sent (origin t) arg
    let f := insMatrix (bodyOf w)
    Proof Δ (invariantAt N p (Mixed.boardFor s t) log (rightHole (bodyOf w))
      (indexNote N q (Exit.key w) (Support.Check.earlier s w)) (push .zero (push q h))
      (copiedEnv q h (lhs x)) (push (lhs x) (push q h)) (LeftPlan.envOf out x) f f
      (lhs (rhs (rhs x))) (lhs (rhs (lhs out)))) := by
  let x := Cert.sent (origin t) arg
  let q := rep (Annotation.frame t)
  have board := LeftPlan.Pages.board (Proof.conjRight (Proof.conjRight (Proof.conjLeft full)))
  have shape := data.reply.frame
  have form := Proof.conjRight (Proof.conjRight (Proof.conjRight shape))
  have scope := Proof.impElim (Proof.conjLeft (Proof.conjRight (Proof.conjRight form))) tag
  have early := Proof.conjLeft scope
  have rows := selfRows board (Env.enlarge early (extendBound (inside data.reply.page.dots.now) (fitOfGap (one q))))
  have parts := SetLog.receive old.back.data (Proof.conjLeft (Proof.conjLeft full)) data.reply.source
  have env := LeftPlan.bindingsAt x shape old.zero (Proof.conjLeft parts)
  have wit := Proof.conjLeft (Proof.conjRight (Proof.conjRight parts))
  have joint := ObjectWalk.Reverse.resetRight (Proof.conjLeft env)
    (Match.project q q rows (Proof.conjRight scope) wit)
  have pos := Proof.conjRight (children old.back.data full data.reply.source)
  exact middleInvariant data.reply.page.dots board early (.conjRight env) joint (.conjLeft (.conjLeft pos))

end Seal.Back
end Ledger
end Depth
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
