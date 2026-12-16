import TimeTravelZF.DenyHeld

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}


namespace TreeScan.Travel.Denials
open Script.Scan Anchor Lowering Exit Reindex Placement Funding
variable {s N g h x y t a b c d i j r u v z k m p l w pc xs frame deps arg ctx f batch out past pivot : Term n}

def atCut (N g : Term n) (e : Proof Δ (Travel.slot (dots s) y b)) :
    Proof Δ (Travel.slot (fst (Exit.page N s g)) y b) := by
  let x := index s g
  have pre := (mapTwo Lists.lookup (Birth.prepareDots N s x (.numeral 2)) (.refl _)).eqTrans e
  have mid := Birth.growIns.points (.numeral 2) (Birth.beginIns N s x (.numeral 2)) pre
  have start := (mapTwo Lists.lookup (mapOne .leftCode (mapOne .rightCode
    (Birth.loopZero N (Birth.mid N s x (.numeral 2))))) (.refl _)).eqTrans mid
  exact Birth.oldSlot N .zero start

def freeze (g : Term n) (h : Proof Δ (held N (fst s) (dots s) y t i b c past pivot f)) :
    Proof Δ (held N (fst (Exit.dst N s g)) (fst (Exit.page N s g)) y t i b c past pivot f) :=
  rebase h (atCut N g) (atCut N g) (Birth.outputPage N (index s g) (.numeral 2))

def prefixSlot (s a d v j z : Term n) (e : Proof Δ (Travel.slot (fst u) y b)) :
    Proof Δ (Travel.slot (dots (result s a d u v j z)) y b) :=
  (mapTwo Lists.lookup (resultDots _ _ _ _ _ _ _) (.refl _)).eqTrans (Birth.old _ e)

def live (N s y t i b c past pivot f : Term n) :=
  Formula.conj (held N (fst s) (dots s) y t i b c past pivot f) (same s y y)

def restore (a d v j z : Term n)
    (h : Proof Δ (held N (fst s) (fst u) y t i b c past pivot f)) :
    Proof Δ (live N (result s a d u v j z) y t i b c past pivot f) := by
  have inPage := Grid.inside (Proof.conjLeft h)
  have big : Proof Δ (Internal.lower (plus (width u) (size (dots s))) (width u)) :=
    fitOfGap (.refl _)
  exact .conjIntro (rebase h (prefixSlot s a d v j z) (prefixSlot s a d v j z)
    (fun e => (mapTwo Lists.lookup (pairFields.left _ _) (.refl _)).eqTrans e))
    (Grid.resultRefl a d v j z (extendBound big inPage))

def positive (f : Term n) : Proof Δ (Internal.lower (required f) .one) :=
  incBound (fitOfGap (zeroAdd _))

def useLive (h : Proof Δ (live N s y t i b c past pivot f)) :
    Return Δ N s y t i b c past pivot y :=
  (unpack (.conjLeft h)).ready (positive f) (.conjRight h)

def carry (d u v j z : Term n)
    (h : Proof Δ (held N (fst s) (dots s) y t i b c past pivot f))
    (room : Proof Δ (Internal.lower (credit a) (.unary .succ (required f)))) :
    Proof Δ (live N (result s a d u v j z) (plus (width u) y) (plus (width u) t) i
      (copy b (width u) (cap a)) (copy c (width u) (cap a)) past pivot f) :=
  .conjIntro (pack ((unpack h).carry d u v j z room))
    (Grid.copiedRefl a d u v j z (.conjLeft h))

end TreeScan.Travel.Denials

end TimeTravelZF.Aux.Replay.Numeric.Internal
