import TimeTravelZF.LinkVaultSpecialSupportDraw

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
def previous (a : Term n) := Term.unary .pred (plus a (.numeral 5))
def baseState (N s x : Term n) := loop N (mid N s x (.numeral 4)) .zero

def back (a : Term n) :
    Proof Δ (.eq (previous a) (plus a (.numeral 4))) :=
  (mapOne .pred (addSucc a (.numeral 4))).eqTrans (predSucc _)

def baseAtFour (N s x : Term n) :
    At Δ (baseState N s x) (previous (count s)) (previous (clock s)) :=
  ((insertAt N s x (.numeral 4) 4).change (loopZero N (mid N s x (.numeral 4)))).reindex
    (back _).symmEq (back _).symmEq

def predecessor (N s x : Term n) :
    Proof Δ (Travel.slot (fst (collectionPage N s x)) (previous (count s))
      (point N (previous (count s)) (previous (clock s)) .one)) := by
  have h := (baseAtFour (Δ := Δ) N s x).birthSlot (t := .zero) N (zeroBranch _ _)
  have e := loopNext (Δ := Δ) N (mid N s x (.numeral 4)) .zero
  have d := (mapTwo Lists.lookup (mapOne .leftCode (mapOne .rightCode e)) (.refl _)).eqTrans h
  exact Birth.oldSlot N .zero (Birth.oldSlot N .zero d)

def keepEdge (N : Term n) (l : Proof Δ (Internal.lower (count s) (inc i)))
    (r : Proof Δ (Internal.lower (count s) (inc j)))
    (e : Proof Δ (mem (Birth.below s) (pair i j))) :
    Proof Δ (mem (Birth.below (roof N (roof N s))) (pair i j)) :=
  Birth.preserveEdge N .zero
    (replaceBound (countNext N s .zero).symmEq (.refl _) (withinNext l))
    (replaceBound (countNext N s .zero).symmEq (.refl _) (withinNext r))
    (Birth.preserveEdge N .zero l r e)

def pageBelow (past : Term n) := snd (fst (snd past))

def collectionEdge (N x : Term n)
    (early : Proof Δ (Internal.lower (previous (count s)) (inc i))) :
    Proof Δ (mem (pageBelow (collectionPage N s x)) (pair i (previous (count s)))) := by
  have pos := (baseAtFour (Δ := Δ) N s x).pos
  have low := replaceBound pos.symmEq (.refl _) early
  have edge := Birth.roofAbove N low
  have e := loopNext (Δ := Δ) N (mid N s x (.numeral 4)) .zero
  have graph := mapOne .rightCode (mapOne .leftCode (mapOne .rightCode (mapOne .rightCode e)))
  have here := (mapTwo Lists.member graph (mapTwo .pairCode (.refl i) pos.symmEq)).eqTrans edge
  have widthEq := (mapOne Lists.size (mapOne .leftCode (mapOne .rightCode e))).eqTrans
    ((countNext _ _ _).eqTrans (mapOne .succ pos))
  exact keepEdge N (replaceBound widthEq.symmEq (.refl _) (withinNext early))
    (replaceBound widthEq.symmEq (.refl _) (withinSelf _)) here
end Support
end Special
end Vault
end Cert

end TreeScan.Travel.Inputs.Archive.Links

end TimeTravelZF.Aux.Replay.Numeric.Internal
