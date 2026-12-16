import TimeTravelZF.TripAgreementProofTreeNumericContext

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
namespace NumericLift
open Cert.Vault.Correspondence (agreement)
open Track.Batch
open Library.Encode Source.Quote

open Track.Batch.Numerical ObjectWalk
def inverse (A : F) (σ : Nat → Num) :
    Preserves Δ (val (form (A.substN σ))) (val (form A)) := by
  cases A <;> simp only [F.substN,form]
  case eq => exact unchanged 0 (by decide) _
  case mem => exact unchanged 1 (by decide) _
  case prec => exact unchanged 2 (by decide) _
  case roof => exact unchanged 3 (by decide) _
  case bank => exact unchanged 4 (by decide) _
  case row => exact rowAtom _ _ _
  case numEq => exact numericAtom 6 (by decide) (by decide) _ _
  case lt => exact numericAtom 7 (by decide) (by decide) _ _
  case neg A => exact underNeg (inverse A σ)
  case conj A B => exact underPair (inverse A σ) (inverse B σ)
  case ex A => exact underObject (inverse A σ)
  case exN A => exact underNumber (inverse A (Aux.under σ))
termination_by structural A

def inverseTests (A : F) (σ : Nat → Num)
    (old : Proof Δ (Joint.valid f (val (form (A.substN σ))) s m q)) :
    Proof Δ (Joint.valid f (val (form A)) s m q) :=
  .conjIntro (inverse A σ (withinSelf _) (withinSelf _) (withinSelf _) (.conjLeft old))
    (inverse A σ (withinSelf _) (withinSelf _) (withinSelf _) (.conjRight old))

def inverseBody (A : F) (σ : Nat → Num)
    (tagged : Proof Δ (.eq (hd (val (form A))) (.numeral 8)))
    (old : Proof Δ (Joint.valid f (tl (val (form (A.substN σ)))) s m q)) :
    Proof Δ (Joint.valid f (tl (val (form A))) s m q) := by
  have prior := (Proof.conjLeft (Links.weak (Signature.reverse (Signature.numbers A σ)))).eqTrans tagged
  have whole := changeRight (tagShape prior).symmEq (ObjectWalk.Reverse.negate old)
  exact Joint.neg (changeRight (tagShape tagged) (inverseTests A σ whole))

def inverseLeaf (A : F) (σ : Nat → Num)
    (e : Proof Δ (.eq (Env.obj y) (Env.obj v)))
    (link : Proof Δ (agreement y v (val (form (A.substN σ))) (val (form A))))
    (old : Proof Δ (valid N p s log y (val (form (A.substN σ))) x c))
    (small : Proof Δ (Cert.terminalTag (val (form A)))) :
    let f := val (form A)
    Proof Δ (valid N p s log v f x (node (header f x v (pointer c)) .zero .zero)) := by
  have row := transform (Signature.reverse (Signature.numbers A σ)) link (fun tag => inverseBody A σ tag)
    (ProofTree.active old)
  have base := mapTwo .pairCode (Proof.refl N) (mapTwo .pairCode (Proof.refl p)
    (mapTwo .pairCode (Proof.refl s) (mapTwo .pairCode (Proof.refl log)
      (mapTwo .pairCode (Proof.refl v) e.symmEq))))
  exact leaf ((mapTwo testAt (.refl _) base).eqTrans row) small
end NumericLift
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
