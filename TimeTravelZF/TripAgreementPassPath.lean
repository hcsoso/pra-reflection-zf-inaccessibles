import TimeTravelZF.TripAgreementWalkRegression

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}

namespace TreeScan.Travel.Agreement
open Script.Scan Grid Birth Anchor
variable {s N g h x y t a b c d i j r u v z k m p l w f q : Term n}

namespace ObjectWalk
open Occurrence Inputs
namespace Pass
variable {opening : Bool}
def level (opening : Bool) (d : Term n) := if opening then Term.unary .succ d else d
def extend (opening : Bool) (a x : Term n) := if opening then push a x else x
def change (opening : Bool) (u v a b : Term n) :=
  Formula.conj (.eq (board u) (board v))
    (.conj (.eq (extend opening a (saved u)) (saved v))
    (.conj (.eq (extend opening b (caller u)) (caller v))
      (if opening then agrees (board u) a b else .eq .zero .zero)))

structure Path (Δ : List (Formula n)) (opening : Bool) (u r v p a b : Term n) where
  data : Proof Δ (change opening u v a b)
  depth : Proof Δ (.eq (Rename.depth u r) (level opening (Rename.depth v p)))

def Path.weaken (H : Path Δ opening u r v p a b) (P : Formula n) :
    Path (P :: Δ) opening u r v p a b :=
  ⟨PRA.under _ H.data,PRA.under _ H.depth⟩

def Path.slot (H : Path Δ opening u r v p a b) (old : Proof Δ (atSlot u r i j)) :
    Proof Δ (atSlot v p i j) := by
  have e := Proof.conjLeft H.data
  have x := Proof.conjLeft (Proof.conjRight H.data)
  have y := Proof.conjLeft (Proof.conjRight (Proof.conjRight H.data))
  cases opening
  · exact changeContext e H.depth x y old
  · have w := Proof.conjRight (Proof.conjRight (Proof.conjRight H.data))
    have h := changeContext (.refl _) H.depth (.refl _) (.refl _) old
    exact changeContext e (.refl _) x y (openOne h w)

def Path.bind (H : Path Δ opening u r v p a b)
    (L : Rename.Room Δ f r u) (R : Rename.Room Δ f p v)
    (lt : Proof Δ (Internal.lower f (.unary .succ i))) :
    Path Δ opening u (.unary .pred r) v (.unary .pred p) a b := by
  refine ⟨H.data,(L.deeper lt).eqTrans ((mapOne .succ H.depth).eqTrans ?_)⟩
  cases opening
  · exact (R.deeper lt).symmEq
  · exact mapOne .succ (R.deeper lt).symmEq

def Path.atoms (H : Path Δ opening u r v p a b) (old : Proof Δ (ObjectWalk.atoms f g r u)) :
    Proof Δ (ObjectWalk.atoms f g p v) := by
  refine .conjIntro (.impIntro ?_) (.conjIntro (.impIntro (.impIntro ?_)) (.impIntro ?_))
  · have A := H.weaken (Internal.lower (.numeral 2) (hd f))
    have h := Proof.impElim (.conjLeft (PRA.under (Internal.lower (.numeral 2) (hd f)) old)) assumeEq
    exact .conjIntro (A.slot (.conjLeft h)) (A.slot (.conjRight h))
  · let P := Internal.lower (hd f) (.numeral 3)
    let Q := Internal.lower (.numeral 4) (hd f)
    have h := Proof.impElim (.conjLeft (.conjRight (PRA.under P old))) assumeEq
    exact ((H.weaken P).weaken Q).slot (.impElim (PRA.under Q h) assumeEq)
  · exact (H.weaken _).slot (.impElim (.conjRight (.conjRight (PRA.under _ old))) assumeEq)
end Pass
end ObjectWalk

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
