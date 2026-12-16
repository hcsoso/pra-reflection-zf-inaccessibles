import TimeTravelZF.LinkVaultDynamicProjectAtoms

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
namespace Project
variable {op : Program 2}
variable (H : Frame Δ op f r s g t k u v)
include H
def Frame.negative (tag : Proof Δ (.eq (hd f) (.numeral 8))) :
    Proof Δ (same f s g t u v) := by
  have e := reveal (j := 7) tag
  refine H.move e (Rename.Target.atNeg op _ r k (replaceBound (.refl _) e H.fit)) fun J => ?_
  exact (Walk.at8 true _ _ _ J.L).eqTrans ((mapTwo .nodeCode (.refl _)
    (J.child (bodySmaller _ _) (bodySmaller _ _))).eqTrans (Walk.at8 true _ _ _ J.B).symmEq)

def Frame.both (tag : Proof Δ (.eq (hd f) (.numeral 9))) :
    Proof Δ (same f s g t u v) := by
  have e := splitPair (j := 8) tag
  refine H.move e (Rename.Target.atJoin op _ _ r k (replaceBound (.refl _) e H.fit)) fun J => ?_
  exact (Walk.at9 true _ _ _ _ J.L).eqTrans ((mapTwo .nodeCode (.refl _) (mapTwo .pairCode
    (J.child (leftSmaller _ _ _) (leftSmaller _ _ _))
    (J.child (rightSmaller _ _ _) (rightSmaller _ _ _)))).eqTrans (Walk.at9 true _ _ _ _ J.B).symmEq)

def Frame.object (tag : Proof Δ (.eq (hd f) (.numeral 10))) :
    Proof Δ (same f s g t u v) := by
  have e := reveal (j := 9) tag
  refine H.move e (Rename.Target.atExists op _ r k (replaceBound (.refl _) e H.fit)) fun J => ?_
  exact (Walk.at10 true _ _ _ J.L).eqTrans ((mapTwo .nodeCode (.refl _)
    (J.obj (bodySmaller _ _) (bodySmaller _ _))).eqTrans (Walk.at10 true _ _ _ J.B).symmEq)
end Project
end Dynamic
end Vault
end Cert

end TreeScan.Travel.Inputs.Archive.Links

end TimeTravelZF.Aux.Replay.Numeric.Internal
