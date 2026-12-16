import TimeTravelZF.TripAgreementProofTreeNumericReverse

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
def inverseCorrect {y v x c : Term n} (A : F) (σ : Nat → Num)
    (e : Proof Δ (.eq (Env.obj y) (Env.obj v)))
    (link : Proof Δ (agreement y v (val (form (A.substN σ))) (val (form A))))
    (old : Proof Δ (valid N p s log y (val (form (A.substN σ))) x c)) :
    Proof Δ (valid N p s log v (val (form A)) x (rebuild A v x c)) := by
  cases A
  case eq => exact inverseLeaf _ σ e link old (terminal 0 (by decide) _)
  case mem => exact inverseLeaf _ σ e link old (terminal 1 (by decide) _)
  case prec => exact inverseLeaf _ σ e link old (terminal 2 (by decide) _)
  case roof => exact inverseLeaf _ σ e link old (terminal 3 (by decide) _)
  case bank => exact inverseLeaf _ σ e link old (terminal 4 (by decide) _)
  case row => exact inverseLeaf _ σ e link old (terminal 5 (by decide) _)
  case numEq => exact inverseLeaf _ σ e link old (terminal 6 (by decide) _)
  case lt => exact inverseLeaf _ σ e link old (terminal 7 (by decide) _)
  case neg => exact inverseLeaf _ σ e link old (terminal 8 (by decide) _)
  case conj A B =>
    have dst := pairEq (Δ := Δ) A B
    have src := pairEq (Δ := Δ) (A.substN σ) (B.substN σ)
    have kids := ProofTree.split (d := pair (val (form (A.substN σ))) (val (form (B.substN σ)))) (relabel (.refl _) src (.refl _) old)
    have nums := arithmeticPair (castLink src dst link)
    have l := inverseCorrect A σ e (.conjLeft nums) (relabel (.refl _) (pairFields.left _ _) (.refl _) (.conjLeft (.conjRight kids)))
    have r := inverseCorrect B σ e (.conjRight nums) (relabel (.refl _) (pairFields.right _ _) (.refl _) (.conjRight (.conjRight kids)))
    exact castHead dst (.conjLeft kids) (combine (pointer c) l r)
  case ex A =>
    have dst := Library.Encode.tag 10 (ident (Δ := Δ) (form A))
    have src := Library.Encode.tag 10 (ident (Δ := Δ) (form (A.substN σ)))
    have kid := ProofTree.object (relabel (.refl _) src (.refl _) old)
    have nums := arithmeticObject (lhs x) (lhs x) (castLink src dst link)
    have sub := inverseCorrect A σ (extendObjects false _ e) nums (.conjRight (.conjRight kid))
    exact castHead dst (.conjLeft kid) (packObject (pointer c) .zero (.conjLeft (.conjRight kid)) sub)
  case exN A =>
    have dst := Library.Encode.tag 11 (ident (Δ := Δ) (form A))
    have src := Library.Encode.tag 11 (ident (Δ := Δ) (form (A.substN (Aux.under σ))))
    have kid := ProofTree.number (relabel (.refl _) src (.refl _) old)
    have nums := Fusion.Form.openBoth (lhs x) (castLink src dst link)
    have sub := inverseCorrect A (Aux.under σ) (extendObjects true _ e) nums (.conjRight kid)
    exact castHead dst (.conjLeft kid) (packNumber (pointer c) .zero sub)
termination_by structural A

def valueAt (w : Term n) (b : Num) := Term.binary numberAt w (val (num b))

def instanceBody (A : F) (b : Num)
    (old : Proof Δ (Context.usable N p s log y (val (form (A.instN b))) x c)) :
    let v := Env.extended true y (valueAt y b)
    Proof Δ (valid N p s log v (val (form A)) x (rebuild A v x (Reframe.run y c))) := by
  have link : Proof Δ (agreement y (Env.extended true y (valueAt y b))
      (val (form (A.instN b))) (val (form A))) :=
    (Library.Partial.Walk.codeEq _ _).eqTrans
      ((Library.Partial.numberInstance A b (.refl _)).eqTrans (Library.Partial.Walk.codeEq _ _).symmEq)
  exact inverseCorrect A (ZF.push b Signed.Term.var)
    (Proof.conjLeft (Env.extendEq true y _)).symmEq link (Reframe.exactFrame old)
end NumericLift
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
