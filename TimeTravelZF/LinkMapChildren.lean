import TimeTravelZF.LinkMapEarlier

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}


namespace TreeScan.Travel.Inputs.Archive.Links
open Script.Scan Anchor Lowering Exit Reindex Placement Funding Annotation
variable {s N g h x y t a b c d i j r u v z k m p l w pc xs arg ctx f batch out past book log refs ann orig kids : Term n}

namespace Cert
namespace Transport
variable {key other : Term n}
def projected (j : Term n) (eq : Proof Δ (.eq x (evidencePair (lhs x) (rhs x)))) :
    let Y := sent j x
    Proof Δ (.conj (.eq Y (evidencePair (lhs Y) (rhs Y)))
      (.conj (.eq (sent j (lhs x)) (lhs Y)) (.eq (sent j (rhs x)) (rhs Y)))) := by
  have out := (mapTwo sendCode eq (.refl (.unary .succ j))).eqTrans (sendPair _ _ _)
  have e := (mapOne .rightCode (mapOne .pred out)).eqTrans (tailEq _ _)
  have L := ((mapOne .leftCode e).eqTrans (pairFields.left _ _)).symmEq
  have R := ((mapOne .rightCode e).eqTrans (pairFields.right _ _)).symmEq
  exact .conjIntro (out.eqTrans (mapTwo .nodeCode (.refl _) (mapTwo .pairCode L R)))
    (.conjIntro L R)

def pairFacts (s w h x b r : Term n) :=
  Formula.conj (.eq x (evidencePair (lhs x) (rhs x)))
    (.conj (matchesAt (lhs h) (lhs x) b)
      (.conj (matchesAt (rhs h) (rhs x) r)
        (.conj (.eq (value s w b) .one) (.eq (value s w r) .one))))

def descend (ih : Proof Δ (below N p s y z j a d u v key other l log k (address c h)))
    (call : Proof Δ (Denials.usable N p s y z j a d u v key other l))
    (old : Proof Δ (valid (world N p s) (pair log k) f x c))
    (same : Proof Δ (compatible f h))
    (bound : Proof Δ (Internal.lower (Denials.rank other) (Denials.rank f)))
    (tag : Proof Δ (.eq (hd h) (.numeral 9))) :
    let table := prior a u j c h
    Proof Δ (pairFacts (world N p (result s a d u v j z)) (pair log k) h (sent j x)
      (child c h table (lhs c) (firstTarget h)) (child c h table (rhs c) (rhs h))) := by
  have limits := descent (Proof.conjLeft old) tag
  have F := exposePair ((Proof.conjLeft (weak same)).eqTrans tag)
  have H := exposePair tag
  have parts := ordered (Links.join (formulaEq F.symmEq) (Links.join same (formulaEq H)))
  have both := childrenAt (relabel F (.refl _) old)
  have data := Proof.conjRight both
  have grades := componentBounds (Δ := Δ) (lhs f) (rhs f)
  have parent := replaceBound (.refl _) (mapOne gradeCode F) bound
  have sentEq := projected j (Proof.conjLeft both)
  have L := earlier ih (Proof.conjLeft limits) call (Proof.conjLeft data) (Proof.conjLeft parts)
    (extendBound parent (.conjLeft grades))
  have R := earlier ih (Proof.conjRight limits) call (Proof.conjRight data) (Proof.conjRight parts)
    (extendBound parent (.conjRight grades))
  have redirect := mapThree .readTable (.refl (address c h)) (.refl (prior a u j c h))
    (mapTwo .pairCode (.refl (lhs c)) (targetPair tag))
  have A := replaceTree (redirect.eqTrans (readChild a u j (Proof.conjLeft limits)))
    (relabel (.refl _) (Proof.conjLeft (Proof.conjRight sentEq)) L)
  have B := replaceTree (readChild a u j (Proof.conjRight limits))
    (relabel (.refl _) (Proof.conjRight (Proof.conjRight sentEq)) R)
  exact .conjIntro (.conjLeft sentEq) (.conjIntro (.conjLeft A)
    (.conjIntro (.conjLeft B) (.conjIntro (.conjRight A) (.conjRight B))))
end Transport
end Cert

end TreeScan.Travel.Inputs.Archive.Links

end TimeTravelZF.Aux.Replay.Numeric.Internal
