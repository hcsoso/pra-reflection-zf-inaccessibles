import TimeTravelZF.LinkVaultSpecialSupportCheckSourceStamp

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
namespace Special
variable {frame deps kind key : Term n}
namespace Support
open Birth
namespace Check
namespace Origin
variable {labels shelf zs : Term n}
open Denials (rank)
def unbind (h : Proof Δ (Internal.lower N (rank (tagTerm 10 f)))) :
    Proof Δ (Internal.lower N (rank f)) :=
  replaceBound (.refl _) (Denials.binderRank 0 _) h

def second (h : Proof Δ (Internal.lower N (rank (targetJoin f g)))) :
    Proof Δ (Internal.lower N (rank g)) :=
  extendBound h (.conjRight (Cert.componentBounds _ _))

def first (h : Proof Δ (Internal.lower N (rank (targetJoin f g)))) :
    Proof Δ (Internal.lower N (rank f)) :=
  extendBound h (.conjLeft (Cert.componentBounds _ _))

def openNeg (h : Proof Δ (Internal.lower N (rank (neg f)))) :
    Proof Δ (Internal.lower N (required f)) :=
  replaceBound (.refl _) (Denials.negRank _) h

def insertGrades (paid : Proof Δ (Internal.lower N
    (required (.unary TriggerKeys.insertKey (pair i (pair b c)))))) :
    Proof Δ (.conj (Internal.lower N (required (leftHole c)))
      (.conj (Internal.lower N (required (rightHole c)))
        (Internal.lower N (inc (inc (required (insMatrix c))))))) := by
  have root := replaceBound (.refl _) (mapOne gradeCode (insertKey i b c)) (withinPrev paid)
  have pairBound := second (second (unbind root))
  have L := openNeg (first pairBound)
  have R := openNeg (second pairBound)
  have step := openNeg (second (unbind (withinSelf (Δ := Δ) (rank (leftHole c)))))
  have keyEq := mapOne gradeCode (insertKey (Δ := Δ) i b c)
  have head := openNeg (first (second (second (unbind (replaceBound (.refl _) keyEq (withinSelf _))))))
  exact .conjIntro L (.conjIntro R (extendBound paid (incBound (extendBound head (incBound step)))))

def collectionGrades (paid : Proof Δ (Internal.lower N
    (required (.unary TriggerKeys.collectKey (pair a c))))) :
    Proof Δ (.conj (Internal.lower N (required (colHole a c)))
      (Internal.lower N (inc (inc (required (colMatrix c)))))) := by
  have root := mapOne gradeCode (collectionKey (Δ := Δ) a c)
  have top := openNeg (unbind (replaceBound (.refl _) root (withinPrev paid)))
  have underNeg := openNeg (second (second (unbind (withinSelf (Δ := Δ) (rank (colHole a c))))))
  have inner := second (unbind (withinSelf (Δ := Δ)
    (rank (tagTerm 10 (targetJoin (joinCode 1 .zero (.numeral 2)) (colMatrix c))))))
  have deep := extendBound underNeg (incBound inner)
  have head := openNeg (unbind (replaceBound (.refl _) root (withinSelf _)))
  exact .conjIntro top (extendBound paid (incBound (extendBound head (incBound deep))))
end Origin
end Check
end Support
end Special
end Vault
end Cert

end TreeScan.Travel.Inputs.Archive.Links

end TimeTravelZF.Aux.Replay.Numeric.Internal
