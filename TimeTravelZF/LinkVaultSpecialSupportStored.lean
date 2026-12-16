import TimeTravelZF.LinkVaultSpecialSupportBudget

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
/-- The earlier graph page stays in the archive. The marked page only
has to supply the three original dots when it becomes the prefix. -/
def stored (N pages u v k b past : Term n) :=
  Formula.conj (Travel.slot pages (inc (inc k)) past)
    (.conj (.eq (Travel.width past) (inc (inc v)))
    (.conj (Travel.slot (fst past) v (point N v k b))
    (.conj (Travel.slot (fst past) (inc v) (point N (inc v) (inc k) .one))
    (.conj (Travel.slot (fst u) v (point N v k b))
    (.conj (Travel.slot (fst u) (inc v) (point N (inc v) (inc k) .one))
      (Travel.slot (fst u) (inc (inc v)) (point N (inc (inc v)) (inc (inc k)) .one)))))))

def schema : Formula 7 := stored (.var 0) (.var 1) (.var 2) (.var 3) (.var 4) (.var 5) (.var 6)

theorem free : QuantifierFree schema := by
  repeat' first | apply QuantifierFree.conj | exact .eq _ _

def marked (N s x : Term n) := snd (roof N (originAt N s x))

def onMarked (N x : Term n) (h : Proof Δ (Travel.slot (dots s) i b)) :
    Proof Δ (Travel.slot (fst (marked N s x)) i b) := by
  have prep := (mapTwo Lists.lookup (prepareDots N s x (.numeral 2)) (.refl _)).eqTrans h
  have midHit := growIns.points (.numeral 2) (beginIns N s x (.numeral 2)) prep
  have eq := loopZero (Δ := Δ) N (mid N s x (.numeral 2))
  exact Birth.oldSlot N .zero
    ((mapTwo Lists.lookup (mapOne .leftCode (mapOne .rightCode eq)) (.refl _)).eqTrans midHit)

def Evidence.save (h : Evidence Δ N s v k b past) (x : Term n) :
    Proof Δ (stored N (fst (post N s x .zero)) (marked N s x) v k b past) :=
  .conjIntro (outputPage N x (.numeral 2) h.archived)
    (.conjIntro h.width (.conjIntro h.before (.conjIntro h.first
      (.conjIntro (onMarked N x h.now) (.conjIntro (onMarked N x h.key) (onMarked N x h.mark))))))

def updatePages (h : Proof Δ (stored N g u v k b past))
    (keep : Proof Δ (Travel.slot log (inc (inc k)) past)) :
    Proof Δ (stored N log u v k b past) := .conjIntro keep (.conjRight h)

def drawStored (x l : Term n) (h : Proof Δ (stored N (fst s) u v k b past)) :
    Proof Δ (stored N (fst (output N s x l)) u v k b past) :=
  updatePages h (outputPage N x l (.conjLeft h))

def tripStored (a d w z j y : Term n) (h : Proof Δ (stored N (fst s) u v k b past)) :
    Proof Δ (stored N (fst (result s a d w z j y)) u v k b past) :=
  updatePages h ((mapTwo Lists.lookup (pairFields.left _ _) (.refl _)).eqTrans (.conjLeft h))

def restore (a d w j y : Term n) (h : Proof Δ (stored N (fst s) u v k b past)) :
    Evidence Δ N (result s a d u w j y) v k b past := by
  have e := Proof.conjRight h
  have page := Proof.conjRight e
  have ds := Proof.conjRight (Proof.conjRight page)
  exact ⟨.conjLeft (tripStored a d u w j y h),.conjLeft e,.conjLeft page,.conjLeft (.conjRight page),
    Denials.prefixSlot _ _ _ _ _ _ (.conjLeft ds),
    Denials.prefixSlot _ _ _ _ _ _ (.conjLeft (.conjRight ds)),
    Denials.prefixSlot _ _ _ _ _ _ (.conjRight (.conjRight ds))⟩
end Support
end Special
end Vault
end Cert

end TreeScan.Travel.Inputs.Archive.Links

end TimeTravelZF.Aux.Replay.Numeric.Internal
