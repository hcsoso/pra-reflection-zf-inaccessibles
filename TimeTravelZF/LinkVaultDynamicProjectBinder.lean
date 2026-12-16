import TimeTravelZF.LinkVaultDynamicProjectLogic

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
open Links.Signature
/-- Raw codes beyond the last quantifier use the final numerical branch. -/
def deep (hi : Proof Δ (Internal.lower z (.numeral 11))) (room : Rename.Room Δ (push z a) s u) :
    Proof Δ (.eq (Walk.entry true (push z a) s u) (push z (Walk.entry true a (.unary .pred s) u))) := by
  let ts := Walk.inputs true (push z a) s u
  have e := Walk.original (Δ := Δ) true (push z a) s u
  have tag := (firstEq e).eqTrans (headEq _ _)
  have arg := (moreEq e).eqTrans (tailEq _ _)
  have out := Walk.read arg (unaryComp .pred _ ts (Walk.rem true _ s u))
    (TreeScan.underBinder room.fits (bodySmaller _ _))
  have h10 := extendBound hi (fitOfGap (numeralSum 10 1))
  have h6 := extendBound hi (fitOfGap (numeralSum 6 5))
  have h5 := extendBound hi (fitOfGap (numeralSum 5 6))
  refine (courseEquation (Walk.step true) _ u).eqTrans ?_
  unfold Walk.step
  exact binaryComp .nodeCode _ _ ts tag (pastTag 5 _ tag h5 (pastTag 6 _ tag h6
    (pastTag 8 _ tag (hi8 h10) (pastTag 9 _ tag (hi9 h10) (pastTag 10 _ tag h10
      (pastTag 11 _ tag hi out))))))

def Frame.number (H : Frame Δ op f r s g t k u v)
    (hi : Proof Δ (Internal.lower (hd f) (.numeral 11))) :
    Proof Δ (same f s g t u v) := by
  have e := Signature.expose (extendBound hi (fitOfGap (numeralSum 10 1)))
  refine H.move e (Signature.renamedBinder op _ r k hi (replaceBound (.refl _) e H.fit)) fun J => ?_
  exact (deep hi J.L).eqTrans ((mapTwo .nodeCode (.refl _)
    (J.num (bodySmaller _ _) (bodySmaller _ _))).eqTrans (deep hi J.B).symmEq)
end Project
end Dynamic
end Vault
end Cert

end TreeScan.Travel.Inputs.Archive.Links

end TimeTravelZF.Aux.Replay.Numeric.Internal
