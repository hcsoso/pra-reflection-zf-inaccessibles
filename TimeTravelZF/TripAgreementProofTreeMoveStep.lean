import TimeTravelZF.TripAgreementProofTreeMoveTest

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
namespace Move
open Context (owner usable checks)
variable {dst nextLog ctx xs cs : Term n}

structure Change (N p s log dst nextLog : Term n) where
  edge : ∀ {Γ : List (Formula n)} {x : Term n}, Proof Γ (agrees s x x) → Proof Γ (agrees dst x x)
  caller : ∀ {Γ : List (Formula n)} {f x t r w m g y : Term n},
    Proof Γ (Track.caller N p s log f x t r w m g y (Env.obj y)) →
    Proof Γ (Track.caller N p dst nextLog f x t r w m g y (Env.obj y))

variable (D : Change N p s log dst nextLog)
include D

def Change.row (old : Proof Δ (Inputs.row testAt (baseAt N p s log y (Env.obj y)) f x z)) :
    Proof Δ (Inputs.row testAt (baseAt N p dst nextLog y (Env.obj y)) f x z) := by
  have h := Track.Batch.take old
  exact Track.Batch.give (.impIntro (D.caller (.impElim (PRA.under _ h) assumeEq)))

def Change.node (ih : Proof Δ (below N p s log dst nextLog c))
    (old : Proof Δ (valid N p s log y f x c)) : Proof Δ (valid N p dst nextLog y f x c) := by
  have shape := Proof.conjLeft old
  have left := replaceBound shape.symmEq (.refl _) (leftSmaller _ _ _)
  have right := replaceBound shape.symmEq (.refl _) (rightSmaller _ _ _)
  have src := ProofTree.read old
  have pairCase := Proof.conjLeft (Proof.conjRight src)
  have binders := Proof.conjRight (Proof.conjRight src)
  refine Path.changeCert shape (make (.conjIntro (D.row (.conjLeft src))
    (.conjIntro (.impIntro ?_) (.conjIntro (.impIntro ?_) (.impIntro ?_)))))
  · let P := Formula.eq (hd f) (.numeral 9)
    have kids := Proof.impElim (PRA.under P pairCase) assumeEq
    exact .conjIntro (.conjLeft kids) (.conjIntro
      (earlier (PRA.under P ih) (PRA.under P left) (.conjLeft (.conjRight kids)))
      (earlier (PRA.under P ih) (PRA.under P right) (.conjRight (.conjRight kids))))
  · let P := Formula.eq (hd f) (.numeral 10)
    have kid := Proof.impElim (PRA.under P (Proof.conjLeft binders)) assumeEq
    exact .conjIntro (.conjLeft kid) (.conjIntro (D.edge (.conjLeft (.conjRight kid)))
      (earlier (PRA.under P ih) (PRA.under P left) (.conjRight (.conjRight kid))))
  · let P := Formula.eq (hd f) (.numeral 11)
    have kid := Proof.impElim (PRA.under P (Proof.conjRight binders)) assumeEq
    exact .conjIntro (.conjLeft kid) (earlier (PRA.under P ih) (PRA.under P left) (.conjRight kid))

def Change.advance (ih : Proof Δ (below N p s log dst nextLog i)) :
    Proof Δ (below N p s log dst nextLog (.unary .succ i)) := by
  let P := valid N p s log (owner i) (form i) (proofAt i) i
  have law : Proof Δ (claim N p s log dst nextLog i) :=
    .impIntro (.conjRight (D.node (PRA.under P ih) (.logical (.premise .zero))))
  rw [← inst] at law
  exact (Inputs.yes ((testEq _ _ _ _ _ _ _).eqTrans ((Test.correct _ free).give law))).eqTrans ih
end Move
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
