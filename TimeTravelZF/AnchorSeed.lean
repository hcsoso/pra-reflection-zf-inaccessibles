import TimeTravelZF.AnchorTrack

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}


namespace TreeScan.Travel.Anchor
open Script.Scan Grid Birth
variable {s N g h x y t a b c d i j r u v z k m : Term n}

def initial (N : Term n) := Term.unary seedCode N
def leftDot (N : Term n) := dot .one .zero N .zero
def rightDot (N : Term n) := dot .one .one N (push .zero .zero)
def initialDots (N : Term n) := push (leftDot N) (push (rightDot N) .zero)
def initialGraph : Term n :=
  pair (push (pair .zero .zero) (push (pair .one .one) .zero)) (push (pair .zero .one) .zero)

def sndPair (p q : Program 1) (ys : Fin 1 → Term n) (e : Proof Δ (.eq (.app q ys) b)) :
    Proof Δ (.eq (snd (.app (pairCode.apply₂ p q) ys)) b) :=
  (mapOne .rightCode (binaryComp .pairCode p q ys (.refl _) e)).eqTrans (pairFields.right _ _)

def seedBoard (N : Term n) :
    Proof Δ (.eq (snd (initial N)) (pair (initialDots N) (pair initialGraph (pair N .zero)))) := by
  let ys : Fin 1 → Term n := Fin.cases N Fin.elim0
  have p : Proof Δ (.eq (.app (.proj 0) ys) N) := .equation (.proj 0 ys)
  have z : Proof Δ (.eq (.app (.zero 1) ys) .zero) := .equation (.zero ys)
  have o := unaryComp .succ _ ys z
  have l := binaryComp .pairCode _ _ ys o
    (binaryComp .pairCode _ _ ys z (binaryComp .pairCode _ _ ys p z))
  have r := binaryComp .pairCode _ _ ys o (binaryComp .pairCode _ _ ys o
    (binaryComp .pairCode _ _ ys p (binaryComp .nodeCode _ _ ys z z)))
  have ds := binaryComp .nodeCode _ _ ys l (binaryComp .nodeCode _ _ ys r z)
  have same := binaryComp .nodeCode _ _ ys (binaryComp .pairCode _ _ ys z z)
    (binaryComp .nodeCode _ _ ys (binaryComp .pairCode _ _ ys o o) z)
  have down := binaryComp .nodeCode _ _ ys (binaryComp .pairCode _ _ ys z o) z
  exact sndPair _ _ ys (binaryComp .pairCode _ _ ys ds (binaryComp .pairCode _ _ ys
    (binaryComp .pairCode _ _ ys same down) (binaryComp .pairCode _ _ ys p z)))

def seedRest (N : Term n) :
    Proof Δ (.eq (snd (snd (initial N))) (pair initialGraph (pair N .zero))) :=
  (mapOne .rightCode (seedBoard N)).eqTrans (pairFields.right _ _)

def seedAmount (N : Term n) : Proof Δ (.eq (amount (initial N)) N) :=
  (mapOne .leftCode ((mapOne .rightCode (seedRest N)).eqTrans
    (pairFields.right _ _))).eqTrans (pairFields.left _ _)

def seedTrack (N : Term n) : Proof Δ (track (initial N) .zero) := by
  have ds := (mapOne .leftCode (seedBoard (Δ := Δ) N)).eqTrans (pairFields.left _ _)
  have len : Proof Δ (.eq (count (initial N)) (.numeral 2)) :=
    (mapOne Lists.size ds).eqTrans ((sizeCons _ _).eqTrans
      (mapOne .succ ((sizeCons _ _).eqTrans (mapOne .succ sizeNil))))
  have lenEq : Proof Δ (.eq (count (initial N)) (plus (span .zero) .zero)) :=
    len.eqTrans (((mapTwo .add (.refl _) totalNil).eqTrans (addZero _)).symmEq.eqTrans
      (addZero _).symmEq)
  have down := (mapOne .rightCode ((mapOne .leftCode (seedRest (Δ := Δ) N)).eqTrans
    (pairFields.left _ _))).eqTrans (pairFields.right _ _)
  have top : Proof Δ (slot (dots (initial N)) .one (rightDot N)) :=
    cellSlot ((dropNext .zero _).eqTrans ((popMap ((dropZero _).eqTrans ds)).eqTrans (popNode _ _)))
  have hit := changeMem down (memHead _ _)
  have r := inside top
  exact continuous lenEq (.conjIntro (withinPrev r) (.conjIntro r hit)) (.refl _) top
    (pairFields.left _ _)

end TreeScan.Travel.Anchor

end TimeTravelZF.Aux.Replay.Numeric.Internal
