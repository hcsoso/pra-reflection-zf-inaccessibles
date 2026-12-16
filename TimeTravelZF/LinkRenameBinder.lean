import TimeTravelZF.LinkRenameCongr

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}


namespace TreeScan.Travel.Inputs.Archive.Links
open Script.Scan Anchor Lowering Exit Reindex Placement Funding Annotation
variable {s N g h x y t a b c d i j r u v z k m p l w pc xs arg ctx f batch out past book log refs ann orig kids : Term n}

namespace Signature
variable {op : Program 2}
def hi3 (hi : Proof Δ (Internal.lower t (.numeral 10))) : Proof Δ (Internal.lower t (.numeral 3)) :=
  extendBound hi (fitOfGap (numeralSum 3 7))

def expose (hi : Proof Δ (Internal.lower (hd f) (.numeral 10))) :
    Proof Δ (.eq f (push (hd f) (tl f))) := by
  have live : Proof Δ (nonzeroTerm f) := by
    refine .impIntro ?_
    have z : Proof (.eq f .zero :: Δ) (.eq (hd f) .zero) :=
      (mapOne .leftCode ((mapOne .pred assumeEq).eqTrans predZero)).eqTrans leftZero
    exact .impElim (.succNotZero (.numeral 9))
      (endFit (replaceBound z (.refl _) (PRA.under _ hi)))
  exact (PairRange.nonempty live).symmEq

def renamedBinder (op : Program 2) (a r k : Term n)
    (hi : Proof Δ (Internal.lower t (.numeral 11)))
    (fit : Proof Δ (Internal.lower r (push t a))) :
    Proof Δ (.eq (Rename.Target.entry op (push t a) r k)
      (push t (Rename.Target.entry op a r k))) := by
  let ys := Rename.Target.args op (push t a) r k
  have root := Rename.Target.code (Δ := Δ) op (push t a) r k
  have tag := (firstEq root).eqTrans (headEq _ _)
  have arg := (moreEq root).eqTrans (tailEq _ _)
  have hi' := extendBound hi (fitOfGap (numeralSum 10 1))
  have out := Rename.Target.read (s := op) (a := push t a) (r := r) (k := k)
    arg (Rename.Target.allowance op _ r k) (sameLevel fit (bodySmaller _ _))
  refine (courseEquation (Rename.Target.step op) (Rename.key (push t a) r) k).eqTrans ?_
  unfold Rename.Target.step
  exact binaryComp .nodeCode _ _ ys tag (pastTag 3 _ tag (hi3 hi') (pastTag 8 _ tag (hi8 hi')
    (pastTag 9 _ tag (hi9 hi') (pastTag 10 _ tag hi' (pastTag 11 _ tag hi out)))))
end Signature

end TreeScan.Travel.Inputs.Archive.Links

end TimeTravelZF.Aux.Replay.Numeric.Internal
