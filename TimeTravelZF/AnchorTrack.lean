import TimeTravelZF.AnchorIndex

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}


namespace TreeScan.Travel.Anchor
open Script.Scan Grid Birth
variable {s N g h x y t a b c d i j r u v z k m : Term n}

def point (s j : Term n) := Term.unary .pred (.binary Lists.lookup (dots s) j)
def track (s g : Term n) :=
  let i := index s g
  let j := Term.unary .succ i
  Formula.conj (.eq (count s) (plus (span g) i))
    (.conj (boundedEdge s i j)
      (.conj (slot (dots s) j (point s j)) (.eq (fst (point s j)) .one)))

def continuous (len : Proof Δ (.eq (count s) (plus (span g) i)))
    (edge : Proof Δ (boundedEdge s i j))
    (adj : Proof Δ (.eq j (.unary .succ i)))
    (top : Proof Δ (slot (dots s) j b)) (flag : Proof Δ (.eq (fst b) .one)) :
    Proof Δ (track s g) := by
  have e := readAt len
  have f := (mapOne .succ e).eqTrans adj.symmEq
  have readTop := (mapTwo Lists.lookup (.refl (dots s)) f).eqTrans top
  have q := (mapOne .pred readTop).eqTrans (predSucc _)
  have l := replaceBound (.refl _) (mapOne .succ e.symmEq) (Proof.conjLeft edge)
  have r := replaceBound (.refl _) (mapOne .succ f.symmEq) (Proof.conjLeft (Proof.conjRight edge))
  have hit := (mapTwo Lists.member (.refl _) (mapTwo .pairCode e f)).eqTrans
    (Proof.conjRight (Proof.conjRight edge))
  exact .conjIntro (len.eqTrans (mapTwo .add (.refl _) e.symmEq))
    (.conjIntro (.conjIntro l (.conjIntro r hit))
      (.conjIntro (readTop.eqTrans (mapOne .succ q.symmEq)) ((mapOne .leftCode q).eqTrans flag)))

def draw (N x k : Term n) (h : Proof Δ (track s g)) :
    Proof Δ (track (output N s x k) (push (action x k) g)) := by
  have r := Proof.conjRight h
  have top := Proof.conjRight r
  exact continuous (drawWidth N x k (.conjLeft h)) (Birth.stable N x k (.conjLeft r))
    (.refl _) (outputSlot N x k (.conjLeft top)) (.conjRight top)

def trip (a d u v x z y t j : Term n) (h : Proof Δ (track s g)) :
    Proof Δ (track (result s a d u v j z) (push (Travel.move x z y t j) g)) := by
  have r := Proof.conjRight h
  have top := Proof.conjRight r
  exact continuous (tripWidth a d u v x z y t j (.conjLeft h))
    (shiftedEdge a d u v j z (.conjLeft r)) (addSucc _ _)
    (Travel.oldSlot a d u v j z (.conjLeft top))
    ((carried _ _ _).flag.eqTrans (.conjRight top))

def ready (h : Proof Δ (track s g))
    (room : Proof Δ (Internal.lower (amount s) (.unary .succ .one))) :
    DrawReady Δ s (index s g) := by
  have r := Proof.conjRight h
  have edge := Proof.conjLeft r
  have roof := Proof.conjRight r
  exact ⟨.conjLeft edge,inhabited (ceiling (.conjLeft roof) (.conjRight roof)
    (.conjRight (.conjRight edge))),positiveOf (withinPrev room),
    .impIntro (.absurd (.impElim (PRA.under _ (notLast room)) assumeEq))⟩

end TreeScan.Travel.Anchor

end TimeTravelZF.Aux.Replay.Numeric.Internal
