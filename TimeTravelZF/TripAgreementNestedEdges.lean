import TimeTravelZF.TripAgreementNestedRows

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}

namespace TreeScan.Travel.Agreement
open Script.Scan Grid Birth Anchor
variable {s N g h x y t a b c d i j r u v z k m p l w f q : Term n}

namespace ObjectWalk.Nested
open Occurrence Inputs

open Joint (probe mask forced)
open Triple (scopeSlot bound)

/-- The live coordinates need only agree with a common point. The
two-edge path is closed on the destination board. -/
def copied (a b u v k z : Term n) (A : Proof Δ (agrees s m y)) (B : Proof Δ (agrees s w y)) :
    Proof Δ (agrees (result s a b u v k z) (plus (width u) m) (plus (width u) w)) := by
  have L := offset (width u) (Proof.conjLeft A)
  have M := offset (width u) (Proof.conjLeft (Proof.conjRight A))
  have R := offset (width u) (Proof.conjLeft B)
  have e := (countTrip (Δ := Δ) s a b u v k z).symmEq
  have first := liveEdge a b u v k (Proof.conjLeft (Proof.conjRight (Proof.conjRight A)))
  have last := liveEdge a b u v k (Proof.conjLeft (Proof.conjRight (Proof.conjRight B)))
  exact .conjIntro (replaceBound e (.refl _) L) (.conjIntro (replaceBound e (.refl _) R)
    (.conjIntro
      (changeMem (pasteEq _ _ _ _ _ _ _) (satPath _ L M R (direct first) (reverse last)))
      (changeMem (pasteEq _ _ _ _ _ _ _) (satPath _ R M L (direct last) (reverse first)))))

def connect (b k z : Term n) (old : Proof Δ (relation s u a v i x m))
    (A : Proof Δ (agrees s m y)) (B : Proof Δ (agrees s w y)) :
    Proof Δ (agrees (result s a b u v k z) x (plus (width u) w)) := by
  refine casesOf (P := Formula.eq x (plus (width u) m)) (Q := saved s u a v i x m) old ?_ ?_
  · exact Occurrence.transport (Proof.symmEq assumeEq) (.refl _) (PRA.under _ (copied a b u v k z A B))
  · let P := saved s u a v i x m
    have H : Proof (P :: Δ) P := .logical (.premise .zero)
    have D := Proof.conjRight H
    have E := Proof.conjRight D
    have F := Proof.conjRight (PRA.under P A)
    exact Track.Batch.splice b k z (link (.conjLeft H) (.conjLeft D) (.conjLeft E) (.conjRight E)
      (.conjLeft F) (.conjLeft (.conjRight F))) (PRA.under P B)

def read (ok : Proof Δ (rows s u a v h x m)) (lt : Proof Δ (inRange x i)) :
    Proof Δ (relation s u a v (Env.get h i) (Env.get x i) (Env.get m i)) :=
  decode (atRow ok (replaceBound (.conjLeft ok) (.refl _) lt))

def slot (b k z : Term n) (table : Proof Δ (rows s u a v h x m))
    (A : Proof Δ (matchesAt s d m y i j)) (B : Proof Δ (matchesAt s d w y l j))
    (C : Proof Δ (matchesAt probe d (mask x) (mask y) i j))
    (D : Proof Δ (matchesAt probe d (mask w) (mask y) l j)) :
    Proof Δ (matchesAt (result s a b u v k z) d x (shift w (width u)) i l) := by
  let P := Internal.lower i d
  have left := Proof.impElim (.conjRight (PRA.under P A)) assumeEq
  have scope := Proof.impElim (.conjRight (PRA.under P (scopeSlot C D))) assumeEq
  have used := forced (.conjRight scope)
  have row := read (PRA.under P table) (Joint.present (.conjLeft used))
  have arg := Proof.impElim (.conjRight (PRA.under P B)) (.conjLeft scope)
  exact .conjIntro (.impIntro (bound (PRA.under _ A) (PRA.under _ B) assumeEq))
    (.impIntro (.conjIntro (.conjLeft scope) (Occurrence.transport (.refl _)
      (Rows.shifted _ (.refl _) (Joint.present (.conjRight used)))
      (connect b k z row (.conjRight left) (.conjRight arg)))))
end ObjectWalk.Nested

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
