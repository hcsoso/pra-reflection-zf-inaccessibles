import TimeTravelZF.TripAgreementProofTreeDepthDeepImage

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
namespace Deep
open Cert.Vault.Correspondence (agreement)
variable {dst : Term n}

namespace CompareTrees
open Context (owner)
open Move (proofAt)
variable {send : Bool}

set_option maxHeartbeats 1200000 in
def next (ih : Proof Δ (below send N p s log dst k (pair c d)))
    (src : Proof Δ (valid N p s log y f x c)) (dstTree : Proof Δ (valid N p dst log w g z d))
    (same : Proof Δ (compatible f g)) (link : Proof Δ (agreement y w f g))
    (eq : Proof Δ (.eq z (image send k x))) (h : Proof Δ (ok c)) : Proof Δ (ok d) := by
  have chk := Deep.read src h
  have branches := Proof.conjRight chk
  have S := Proof.conjRight (ProofTree.read src)
  have T := Proof.conjRight (ProofTree.read dstTree)
  have tag := Proof.conjLeft (Links.weak same)
  have left := TreeScan.Compare.smaller (leftBound src) (leftBound dstTree)
  have right := TreeScan.Compare.smaller (rightBound src) (rightBound dstTree)
  refine (mapTwo (paramCourse Deep.step) (Proof.conjLeft dstTree) (.refl .zero)).eqTrans
    (Deep.make _ _ (.conjIntro (rootEntry src same link eq (.conjLeft chk))
      (.conjIntro (.impIntro ?_) (.conjIntro (.impIntro ?_) (.impIntro ?_)))))
  · let P := Formula.eq (hd g) (.numeral 9)
    have tg : Proof (P :: Δ) P := assumeEq
    have tf := (PRA.under P tag).eqTrans tg
    have sf := Cert.exposePair tf
    have sg := Cert.exposePair tg
    have compat := Cert.ordered (Links.join (formulaEq sf.symmEq)
      (Links.join (PRA.under P same) (formulaEq sg)))
    have nums := arithmeticPair (NumericLift.castLink sf sg (PRA.under P link))
    have a := Proof.impElim (PRA.under P (Proof.conjLeft S)) tf
    have b := Proof.impElim (PRA.under P (Proof.conjLeft T)) tg
    have deep := Proof.impElim (PRA.under P (Proof.conjLeft branches)) tf
    have e := pairImage (PRA.under P eq) (.conjLeft a)
    exact .conjIntro
      (earlier (PRA.under P ih) (PRA.under P left) (.conjLeft (.conjRight a)) (.conjLeft (.conjRight b))
        (.conjLeft compat) (.conjLeft nums) (.conjLeft e) (.conjLeft deep))
      (earlier (PRA.under P ih) (PRA.under P right) (.conjRight (.conjRight a)) (.conjRight (.conjRight b))
        (.conjRight compat) (.conjRight nums) (.conjRight e) (.conjRight deep))
  · let P := Formula.eq (hd g) (.numeral 10)
    have tg : Proof (P :: Δ) P := assumeEq
    have tf := (PRA.under P tag).eqTrans tg
    have sf := Cert.Vault.Dynamic.reveal (j := 9) tf
    have sg := Cert.Vault.Dynamic.reveal (j := 9) tg
    have compat := Signature.unbind (Links.join (formulaEq sf.symmEq)
      (Links.join (PRA.under P same) (formulaEq sg)))
    have nums := arithmeticObject (lhs x) (lhs z) (NumericLift.castLink sf sg (PRA.under P link))
    have a := Proof.impElim (PRA.under P (Proof.conjLeft (Proof.conjRight S))) tf
    have b := Proof.impElim (PRA.under P (Proof.conjLeft (Proof.conjRight T))) tg
    have deep := Proof.impElim (PRA.under P (Proof.conjLeft (Proof.conjRight branches))) tf
    have e := objectImage (PRA.under P eq) (.conjLeft a)
    exact earlier (PRA.under P ih) (PRA.under P left) (.conjRight (.conjRight a))
      (.conjRight (.conjRight b)) compat nums e deep
  · let P := Formula.eq (hd g) (.numeral 11)
    have tg : Proof (P :: Δ) P := assumeEq
    have tf := (PRA.under P tag).eqTrans tg
    have sf := Cert.Vault.Dynamic.reveal (j := 10) tf
    have sg := Cert.Vault.Dynamic.reveal (j := 10) tg
    have compat := Signature.unbindNumber (Links.join (formulaEq sf.symmEq)
      (Links.join (PRA.under P same) (formulaEq sg)))
    have nums := Fusion.Form.openBoth (lhs x) (NumericLift.castLink sf sg (PRA.under P link))
    have a := Proof.impElim (PRA.under P (Proof.conjRight (Proof.conjRight S))) tf
    have b := Proof.impElim (PRA.under P (Proof.conjRight (Proof.conjRight T))) tg
    have deep := Proof.impElim (PRA.under P (Proof.conjRight (Proof.conjRight branches))) tf
    have e := numberImage (PRA.under P eq) (.conjLeft a)
    have slots := mapOne .rightCode (mapOne bindings
      (mapTwo (extendFrame true) (.refl w) (Proof.conjLeft e).symmEq))
    exact earlier (PRA.under P ih) (PRA.under P left) (.conjRight a) (.conjRight b)
      compat (nums.eqTrans (Cert.Vault.Frozen.codeEq slots (.refl _))) (.conjRight e) deep

end CompareTrees
end Deep
end Depth
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
