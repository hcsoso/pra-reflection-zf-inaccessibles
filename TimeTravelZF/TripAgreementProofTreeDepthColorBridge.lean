import TimeTravelZF.TripAgreementProofTreeDepthColorCheck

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
namespace Color
open Ledger (related)

variable {m : Nat} {xs : Fin m → Term n} {U V : Program m}

def rightOr (h : Proof Δ (.eq (.app (orP U V) xs) .one))
    (no : Proof Δ (Formula.eq (.app U xs) .one).neg) :
    Proof Δ (.eq (.app V xs) .one) :=
  (Orient.selectNo (u := constNat m 1) no (Proof.refl (.app V xs))).symmEq.eqTrans h

def both (h : Proof Δ (.eq (.app (andP U V) xs) .one)) :
    Proof Δ (.conj (.eq (.app U xs) .one) (.eq (.app V xs) .one)) := by
  refine Orient.split (.eq (.app U xs) .one) ?_ ?_
  · have hit : Proof (.eq (.app U xs) .one :: Δ) (.eq (.app U xs) .one) := assumeEq
    exact .conjIntro hit ((Orient.selectYes (v := constNat m 0) hit (Proof.refl (.app V xs))).symmEq.eqTrans (PRA.under _ h))
  · have no : Proof ((Formula.eq (.app U xs) .one).neg :: Δ) (Formula.eq (.app U xs) .one).neg :=
      .logical (.premise .zero)
    exact .absurd (.impElim (.succNotZero .zero) ((PRA.under _ h).symmEq.eqTrans
      (Orient.selectNo no (numeralEquation xs 0))))

def bridge (old : Proof Δ (valid s g)) (hit : Proof Δ (Grid.passes Grid.bridge (pair i j) (pair k g))) :
    Proof Δ (endpoints s i j) := by
  let ys := Path.binaryArgs (pair i j) (pair k g)
  have p : Proof Δ (.eq (.app (.proj 0) ys) (pair i j)) := .equation (.proj 0 ys)
  have q : Proof Δ (.eq (.app (.proj 1) ys) (pair k g)) := .equation (.proj 1 ys)
  have l := Path.Copy.L p
  have r := Path.Copy.R p
  have es := Path.Copy.R q
  have mid := Path.Copy.L q
  have first := binaryComp Lists.member _ _ ys es (binaryComp .pairCode _ _ ys l r)
  refine Orient.split (mem g (pair i j)) (pairRead (PRA.under _ old) assumeEq) ?_
  let P := (mem g (pair i j)).neg
  have no : Proof (P :: Δ) P := .logical (.premise .zero)
  have sides := both (rightOr (PRA.under P hit) (.impIntro (.impElim (PRA.under _ no)
    ((PRA.under _ (PRA.under P first.symmEq)).eqTrans assumeEq))))
  have a := pairRead (PRA.under P old) ((PRA.under P
    (binaryComp Lists.member _ _ ys es (binaryComp .pairCode _ _ ys l mid)).symmEq).eqTrans
      (Proof.conjLeft sides))
  have b := pairRead (PRA.under P old) ((PRA.under P
    (binaryComp Lists.member _ _ ys es (binaryComp .pairCode _ _ ys mid r)).symmEq).eqTrans
      (Proof.conjRight sides))
  exact .conjIntro (.conjLeft a) (.conjIntro (.conjLeft (.conjRight b))
    (Ledger.transitive (.conjRight (.conjRight a)) (.conjRight (.conjRight b))))

end Color
end Depth
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
