import TimeTravelZF.LinkRenameTest

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}


namespace TreeScan.Travel.Inputs.Archive.Links
open Script.Scan Anchor Lowering Exit Reindex Placement Funding Annotation
variable {s N g h x y t a b c d i j r u v z k m p l w pc xs arg ctx f batch out past book log refs ann orig kids : Term n}

namespace Signature
variable {op : Program 2}
def redirect (eq : Proof Δ (.eq f h))
    (ok : Proof Δ (compatible h (Rename.Target.entry op h r k))) :
    Proof Δ (compatible f (Rename.Target.entry op f r k)) :=
  Links.join (formulaEq eq) (Links.join ok (formulaEq
    (mapTwo (paramCourse (Rename.Target.step op)) (mapTwo .pairCode eq.symmEq (.refl r)) (.refl k))))

def recode (eq : Proof Δ (.eq f h)) (ih : Proof Δ (below op k (pair f r))) :
    Proof Δ (below op k (pair h r)) :=
  (mapTwo (Inputs.check (test op)) (mapTwo .pairCode eq.symmEq (.refl r)) (.refl k)).eqTrans ih

def negative (ih : Proof Δ (below op k (pair f r))) (fit : Proof Δ (Internal.lower r f))
    (tag : Proof Δ (.eq (hd f) (.numeral 8))) :
    Proof Δ (compatible f (Rename.Target.entry op f r k)) := by
  have eq := tagShape tag
  have room := replaceBound (.refl _) eq fit
  have lt := bodySmaller (Δ := Δ) (.numeral 8) (tl f)
  have child := earlier (recode eq ih) (sameLevel room lt)
    (extendBound room (extendBound lt (withinNext (withinSelf _))))
  exact redirect eq (Links.join (negate child) (formulaEq (Rename.Target.atNeg op _ _ k room).symmEq))

def paired (ih : Proof Δ (below op k (pair f r))) (fit : Proof Δ (Internal.lower r f))
    (tag : Proof Δ (.eq (hd f) (.numeral 9))) :
    Proof Δ (compatible f (Rename.Target.entry op f r k)) := by
  have eq := Cert.exposePair tag
  have room := replaceBound (.refl _) eq fit
  have L := leftSmaller (Δ := Δ) (.numeral 9) (lhs f) (rhs f)
  have B := rightSmaller (Δ := Δ) (.numeral 9) (lhs f) (rhs f)
  have l := earlier (recode eq ih) (sameLevel room L)
    (extendBound room (extendBound L (withinNext (withinSelf _))))
  have b := earlier (recode eq ih) (sameLevel room B)
    (extendBound room (extendBound B (withinNext (withinSelf _))))
  exact redirect eq (Links.join (both l b) (formulaEq (Rename.Target.atJoin op _ _ _ k room).symmEq))

def quantified (ih : Proof Δ (below op k (pair f r))) (fit : Proof Δ (Internal.lower r f))
    (hi : Proof Δ (Internal.lower (hd f) (.numeral 10))) :
    Proof Δ (compatible f (Rename.Target.entry op f r k)) := by
  have eq := expose hi
  have room := replaceBound (.refl _) eq fit
  have lt := bodySmaller (Δ := Δ) (hd f) (tl f)
  have child := earlier (recode eq ih) (underBinder room lt) (prevAllowance (extendBound room lt))
  exact redirect eq (Links.join (bind hi child) (formulaEq (renamedBinder op _ _ k hi room).symmEq))
end Signature

end TreeScan.Travel.Inputs.Archive.Links

end TimeTravelZF.Aux.Replay.Numeric.Internal
