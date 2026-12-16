import TimeTravelZF.LinkVaultDynamicRoom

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
abbrev Across (Δ : List (Formula n)) (ys zs : Fin 3 → Term n) (P : Program 3) :=
  Proof Δ (.eq (.app P ys) (.app P zs))

def two (p : Program 2) (h : Across Δ ys zs P) (e : Across Δ ys zs Q) :
    Across Δ ys zs (p.apply₂ P Q) :=
  (binaryComp p _ _ ys h e).eqTrans (binaryComp p _ _ zs (.refl _) (.refl _)).symmEq

def choice (i : Nat) (tag : Across Δ ys zs Rename.tag)
    (yes : Across Δ ys zs P) (no : Across Δ ys zs Q) :
    Across Δ ys zs (ifLt Rename.tag (constNat 3 i) P Q) := by
  have k := (numeralEquation (Δ := Δ) ys i).eqTrans (numeralEquation zs i).symmEq
  exact (ternaryComp .ifZero _ _ _ ys (two .sub k tag) no yes).eqTrans
    (ternaryComp .ifZero _ _ _ zs (.refl _) (.refl _) (.refl _)).symmEq

def sameChild (h : Ready Δ src f r t u v)
    (l : Proof Δ (.eq (.app P (Walk.inputs src f r u)) a))
    (b : Proof Δ (.eq (.app P (Walk.inputs src f t v)) a))
    (lt : Proof Δ (Internal.lower f (.unary .succ a))) :
    Across Δ (Walk.inputs src f r u) (Walk.inputs src f t v) (Rename.readAt P Rename.remaining) :=
  (Walk.read l (Walk.rem _ _ _ _) (sameLevel h.L.fits lt)).eqTrans
    ((h.child lt).eqTrans (Walk.read b (Walk.rem _ _ _ _) (sameLevel h.B.fits lt)).symmEq)

def deepChild (h : Ready Δ src f r t u v)
    (l : Proof Δ (.eq (.app P (Walk.inputs src f r u)) a))
    (b : Proof Δ (.eq (.app P (Walk.inputs src f t v)) a))
    (lt : Proof Δ (Internal.lower f (.unary .succ a))) :
    Across Δ (Walk.inputs src f r u) (Walk.inputs src f t v)
      (Rename.readAt P (pred.apply₁ Rename.remaining)) :=
  (Walk.read l (unaryComp .pred _ _ (Walk.rem _ _ _ _)) (TreeScan.underBinder h.L.fits lt)).eqTrans
    ((h.bind lt).eqTrans (Walk.read b (unaryComp .pred _ _ (Walk.rem _ _ _ _))
      (TreeScan.underBinder h.B.fits lt)).symmEq)

def emptyEq (src : Bool) (r u : Term n) :
    Proof Δ (.eq (Walk.entry src .zero r u) (tagTerm 0 .zero)) := by
  let ys := Walk.inputs src (.zero : Term n) r u
  have tag := (firstEq (Walk.original (Δ := Δ) src .zero r u)).eqTrans
    ((mapOne .leftCode predZero).eqTrans leftZero)
  refine (courseEquation (Walk.step src) _ _).eqTrans ?_
  unfold Walk.step
  exact binaryComp .nodeCode _ _ ys tag (Walk.before 0 4 _ tag (.equation (.zero ys)))
end Dynamic
end Vault
end Cert

end TreeScan.Travel.Inputs.Archive.Links

end TimeTravelZF.Aux.Replay.Numeric.Internal
