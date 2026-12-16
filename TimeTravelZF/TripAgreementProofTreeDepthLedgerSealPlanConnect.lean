import TimeTravelZF.TripAgreementProofTreeDepthLedgerSealPlanStep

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
open Support.Check (rep)
open Support.Check.Scope (bodyOf)
open Support.Check.Origin (insMatrix leftHole Side)
open Annotation (origin)
variable {arg out tape bound e : Term n}

open Cert (sent)

open Support.Check.Scope (argsOf)

def bindingsAt (x : Term n) (shape : Proof Δ (Support.Check.Scope.shape (Annotation.frame t)))
    (zero : Proof Δ (.eq (Annotation.left t) .zero))
    (eq : Proof Δ (Context.equalEnv (Mixed.frameFor t) (Context.owner out))) :
    let w := Annotation.frame t
    Proof Δ (.conj (.eq (Env.obj (envOf out x)) (push (lhs x) (push (rep w) (argsOf w))))
      (.eq (Env.nums (envOf out x)) .zero)) := by
  have frame : Proof Δ (.eq (Mixed.frameFor t) (Annotation.frame t)) := Mixed.selectZero _ _ zero
  have obj := (Proof.conjLeft eq).symmEq.eqTrans (mapOne .leftCode (mapOne bindings frame))
  have nums := (Proof.conjRight eq).symmEq.eqTrans (mapOne .rightCode (mapOne bindings frame))
  have ex := Env.extendEq (Δ := Δ) false (Context.owner out) (lhs x)
  have full := obj.eqTrans (PairRange.nonempty (Proof.conjLeft shape)).symmEq
  exact .conjIntro ((Proof.conjLeft ex).eqTrans (mapTwo .nodeCode (.refl _) full))
    ((Proof.conjRight ex).eqTrans (nums.eqTrans (.conjLeft (.conjRight (.conjRight shape)))))

def connected (labels tape k N p s log y f q g x c : Term n) :=
  let w := Context.owner c
  Formula.conj (TriggerDraw.verified labels N p s log w g x c)
    (.conj (Tree.ok labels tape k s c)
      (.conj (.eq g f) (.conj (.eq (Env.nums y) (Env.nums w))
        (ObjectWalk.Joint.valid g f s (Env.obj w) q))))

def argument (D : Side Δ N s labels f t r (leftHole (bodyOf (Annotation.frame t))))
    (zero : Proof Δ (.eq (Annotation.left t) .zero)) (tag : Proof Δ (SetLog.tag t 3))
    (archive : Proof Δ (pages labels tape N p (Mixed.boardFor s t) log))
    (guard : Proof Δ (check (Mixed.boardFor s t) tape bound (lhs (sent (origin t) arg))
      (rep (Annotation.frame t)) (sealOf (sent (origin t) arg))))
    (parts : Proof Δ (SetLog.parts labels N p s log t arg out 3)) :
    let x := sent (origin t) arg
    let u := Mixed.boardFor s t
    let e := sealOf x
    let y := envOf out x
    Proof Δ (connected labels tape (Records.tick u e) N p (dst N s t tape x) log y
      (insMatrix (bodyOf (Annotation.frame t))) (shift (Env.obj y) (len u e))
      (Records.savedFormula u tape e) (Records.savedArg e) (Records.savedTree u tape e)) := by
  have reply := Match.machineLeft D tag (Pages.records archive) (Pages.boundTo archive)
    (Pages.board archive) (Pages.lengths archive) (.conjLeft archive) guard
  have recd := Body.read (Proof.conjLeft (Proof.conjRight reply))
  have owner := Proof.conjLeft recd
  have frozen := Proof.conjRight (Proof.conjRight (Proof.conjRight (Proof.conjRight (Proof.conjLeft reply))))
  have env := bindingsAt (sent (origin t) arg) D.reply.frame zero (Proof.conjLeft parts)
  have nums := (Proof.conjRight env).eqTrans
    ((Proof.conjRight (Proof.conjRight frozen)).symmEq.eqTrans (.conjRight owner))
  have shifted := mapTwo shiftSlots (Proof.conjLeft env) (Proof.refl
    (len (Mixed.boardFor s t) (sealOf (sent (origin t) arg))))
  have joint := ObjectWalk.Reverse.resetRight shifted (Proof.conjRight (Proof.conjRight reply))
  have changed := ObjectWalk.Reverse.resetRight (Proof.conjLeft owner).symmEq
    (ObjectWalk.Reverse.flipValid joint)
  exact .conjIntro (.conjLeft (.conjRight recd)) (.conjIntro (.conjRight (.conjRight recd))
    (.conjIntro (.conjLeft frozen) (.conjIntro nums (ObjectWalk.Reverse.flipValid changed))))

end Seal.LeftPlan
end Ledger
end Depth
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
