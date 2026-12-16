import TimeTravelZF.LinkVaultDynamicNumber

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}


namespace TreeScan.Travel.Inputs.Archive.Links
open Script.Scan Anchor Lowering Exit Reindex Placement Funding Annotation
variable {s N g h x y t a b c d i j r u v z k m p l w pc xs arg ctx f batch out past book log refs ann orig kids : Term n}

namespace Cert
namespace Vault
variable {vault ident : Term n}
namespace Dynamic
open Library.Partial.Walk
variable {src : Bool} {R : Formula n}
open Library.Partial
variable {ys zs : Fin 3 → Term n} {P Q : Program 3}
namespace Number
open Library
def readBoth (ih : Proof Δ (below w f))
    (a1 : Proof Δ (.eq (.app P (Partial.inputs protectSlot zeroSlot f (Partial.request 0 w))) a))
    (a2 : Proof Δ (.eq (.app P (Eval.inputs f w)) a))
    (lt : Proof Δ (Internal.lower f (.unary .succ a))) :
    let p := readTable.apply₃ (.proj 0 : Program 3) (.proj 1) P
    Rel Δ (Partial.inputs protectSlot zeroSlot f (Partial.request 0 w)) (Eval.inputs f w) p p :=
  via ((Partial.get a1 lt).eqTrans (earlier ih lt)) (Eval.get a2 lt)

def inc (ok : Rel Δ ys zs P P) :
    Rel Δ ys zs (incP P) (Program.add.apply₂ P (constNat 3 1)) :=
  via (incEq (t := .lit (.app P zs)) ok)
    ((binaryComp .add _ _ zs (.refl _) (numeralEquation zs 1)).eqTrans
      ((addSucc _ .zero).eqTrans (mapOne .succ (addZero _))))

def combine (m : Bool) (L : Rel Δ ys zs P P) (B : Rel Δ ys zs Q Q) :
    Rel Δ ys zs (combineP m P Q) ((Partial.op m).apply₂ P Q) :=
  via (combineEq (t := .lit (.app P zs)) (u := .lit (.app Q zs)) m L B)
    (binaryComp _ _ _ zs (.refl _) (.refl _))

def high (ys zs : Fin 3 → Term n) :
    Rel Δ ys zs (zeroSlot.apply₂ (bodyP (.proj 0)) (.proj 2)) (constNat 3 0) := by
  let ts : Fin 2 → Term n := Fin.cases (.app (bodyP (.proj 0)) ys)
    (Fin.cases (.app (.proj 2) ys) Fin.elim0)
  exact via ((binaryComp zeroSlot _ _ ys (.refl _) (.refl _)).eqTrans
    (fixedEq 0 (.equation (.zero ts)))) (numeralEquation zs 0)

def empty (w : Term n) : Proof Δ (claim .zero w) := by
  let y := Partial.inputs protectSlot zeroSlot (.zero : Term n) (Partial.request 0 w)
  let z := Eval.inputs (.zero : Term n) w
  have l := (firstEq (Partial.first (Δ := Δ) protectSlot zeroSlot .zero (Partial.request 0 w))).eqTrans
    ((mapOne .leftCode predZero).eqTrans leftZero)
  have b := (firstEq (Eval.first (Δ := Δ) .zero w)).eqTrans
    ((mapOne .leftCode predZero).eqTrans leftZero)
  refine (courseEquation (Partial.step protectSlot zeroSlot) .zero (Partial.request 0 w)).eqTrans ?_
  unfold Partial.step
  refine takeLt 0 _ l ((low .zero w).eqTrans (mapTwo .nodeCode (.refl _) (Proof.symmEq ?_)))
  refine (courseEquation Eval.step .zero w).eqTrans ?_
  unfold Eval.step
  exact takeLt 0 _ b (.refl _)

def nonempty (ih : Proof Δ (below w (node k a b))) : Proof Δ (claim (node k a b) w) := by
  let f := node k a b
  let y := Partial.inputs protectSlot zeroSlot f (Partial.request 0 w)
  let z := Eval.inputs f w
  have e := Partial.first (Δ := Δ) protectSlot zeroSlot f (Partial.request 0 w)
  have d := Eval.first (Δ := Δ) f w
  have tag := (firstEq e).eqTrans (firstEq d).symmEq
  have A := (moreEq e).eqTrans (tailEq _ _)
  have B := (moreEq d).eqTrans (tailEq _ _)
  have body := readBoth ih A B (bodySmaller _ _)
  have left := readBoth ih ((unaryComp .leftCode _ y A).eqTrans (pairFields.left _ _))
    ((unaryComp .leftCode _ z B).eqTrans (pairFields.left _ _)) (leftSmaller _ _ _)
  have right := readBoth ih ((unaryComp .rightCode _ y A).eqTrans (pairFields.right _ _))
    ((unaryComp .rightCode _ z B).eqTrans (pairFields.right _ _)) (rightSmaller _ _ _)
  have out : Rel Δ y z (Partial.step protectSlot zeroSlot) Eval.step :=
    branch 1 tag (low f w) (branch 2 tag (high y z) (branch 3 tag (inc body)
      (branch 4 tag (combine false left right) (combine true left right))))
  exact (courseEquation (Partial.step protectSlot zeroSlot) f (Partial.request 0 w)).eqTrans
    (out.eqTrans (mapTwo .nodeCode (.refl _) (courseEquation Eval.step f w).symmEq))
end Number
end Dynamic
end Vault
end Cert

end TreeScan.Travel.Inputs.Archive.Links

end TimeTravelZF.Aux.Replay.Numeric.Internal
