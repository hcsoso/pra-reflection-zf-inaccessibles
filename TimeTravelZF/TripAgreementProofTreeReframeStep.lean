import TimeTravelZF.TripAgreementProofTreeReframeTest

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
namespace Reframe
open Context (owner equalEnv)
open Move (form proofAt)
def transfer (ih : Proof Δ (below N p s log w c))
    (old : Proof Δ (valid N p s log y f x c)) : Proof Δ (valid N p s log (frame w y) f x (run w c)) := by
  have shape := Proof.conjLeft old
  have left := replaceBound shape.symmEq (.refl _) (leftSmaller _ _ _)
  have right := replaceBound shape.symmEq (.refl _) (rightSmaller _ _ _)
  have src := ProofTree.read old
  have pairCase := Proof.conjLeft (Proof.conjRight src)
  have binders := Proof.conjRight (Proof.conjRight src)
  refine Path.changeCert (runEq w old) (make (.conjIntro (rowAt w (.conjLeft src))
    (.conjIntro (.impIntro ?_) (.conjIntro (.impIntro ?_) (.impIntro ?_)))))
  · let P := Formula.eq (hd f) (.numeral 9)
    have kids := Proof.impElim (PRA.under P pairCase) assumeEq
    exact .conjIntro (.conjLeft kids) (.conjIntro
      (earlier (PRA.under P ih) (PRA.under P left) (.conjLeft (.conjRight kids)))
      (earlier (PRA.under P ih) (PRA.under P right) (.conjRight (.conjRight kids))))
  · let P := Formula.eq (hd f) (.numeral 10)
    have kid := Proof.impElim (PRA.under P (Proof.conjLeft binders)) assumeEq
    exact .conjIntro (.conjLeft kid) (.conjIntro (.conjLeft (.conjRight kid))
      (relabel (commute _ _ _ _) (.refl _) (.refl _) (earlier (PRA.under P ih) (PRA.under P left) (.conjRight (.conjRight kid)))))
  · let P := Formula.eq (hd f) (.numeral 11)
    have kid := Proof.impElim (PRA.under P (Proof.conjRight binders)) assumeEq
    exact .conjIntro (.conjLeft kid) (relabel (commute _ _ _ _) (.refl _) (.refl _) (earlier (PRA.under P ih) (PRA.under P left) (.conjRight kid)))

def advance (ih : Proof Δ (below N p s log w i)) :
    Proof Δ (below N p s log w (.unary .succ i)) := by
  let P := valid N p s log (owner i) (form i) (proofAt i) i
  have law : Proof Δ (claim N p s log w i) :=
    .impIntro (transfer (PRA.under P ih) (.logical (.premise .zero)))
  rw [← inst] at law
  exact (Inputs.yes ((testEq _ _ _ _ _ _).eqTrans ((Test.correct _ free).give law))).eqTrans ih
end Reframe
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
