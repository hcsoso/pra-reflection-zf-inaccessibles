import TimeTravelZF.UnpackFrames

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}


namespace TreeScan
open Script.Scan Lowering

/-- The new positive assumption is inserted immediately after the
first formula. Removing just that entry restores the old context. -/
def withoutSecond (g : Term n) := push (hd g) (tl (tl g))
def withoutP := nodeCode.apply₂ (tagP contextP) (bodyP (bodyP contextP))
def keepCell (g l : Term n) := unaryCell 1 (withoutSecond g) g l

def insertedRule : Program 3 :=
  gate contextP (nodeCode.apply₂ (tagP contextP) (nodeCode.apply₂ (tagP (bodyP contextP))
    (bodyP (bodyP contextP))))
    (gate current (cellP 1 (fixed 1 withoutP) contextP leftP (.zero 3))
      (gate (contextOf.apply₁ leftP) withoutP (.proj 1)))

def rejoin (g : Term n) := push (hd g) (push (hd (tl g)) (tl (tl g)))
def insertedFacts (x g l y : Term n) :=
  Formula.conj (.eq g (rejoin g)) (.conj (.eq x (keepCell g l))
    (.conj (.eq (ctx l) (withoutSecond g)) (.eq y .one)))

def insertedTest (x g l y z : Term n)
    (eg : Proof Δ (.eq (ctx x) g)) (el : Proof Δ (.eq (lhs x) l)) :
    Tests Δ (input x y z) insertedRule (insertedFacts x g l y) := by
  let xs := input x y z
  have i := currentEq (Δ := Δ) x y z
  have v := (readCtx i).eqTrans eg
  have b := (leftEq x y z).eqTrans el
  have tail := moreEq v
  have rest := moreEq tail
  have old := binaryComp .nodeCode _ _ xs (firstEq v) rest
  have joined := binaryComp .nodeCode _ _ xs (firstEq v)
    (binaryComp .nodeCode _ _ xs (firstEq tail) rest)
  have zero : Proof Δ (.eq (.app (.zero 3) xs) .zero) := .equation (.zero xs)
  have left : Proof Δ (.eq (.app (.proj 1) xs) y) := .equation (.proj 1 xs)
  exact guardTest v joined (guardTest i (buildCell 1 (fixedEq 1 old) v b zero)
    (guardTest (readCtx b) old (finalTest left)))

def rebuildTwo (a b g : Term n) :
    Proof Δ (.eq (push a (push b g)) (rejoin (push a (push b g)))) := by
  have step := tailEq (Δ := Δ) a (push b g)
  have h := (mapOne .leftCode (mapOne .pred step)).eqTrans (headEq b g)
  have t := (mapOne .rightCode (mapOne .pred step)).eqTrans (tailEq b g)
  exact (mapTwo .nodeCode (headEq a _) (mapTwo .nodeCode h t)).symmEq

def dropTwo (a b g : Term n) :
    Proof Δ (.eq (withoutSecond (push a (push b g))) (push a g)) :=
  mapTwo .nodeCode (headEq a _) ((mapOne .rightCode (mapOne .pred (tailEq a _))).eqTrans
    (tailEq b g))

def insertedIntro {q : Program 3} (path : Includes insertedRule q)
    (a b g l : Term n) (ok : Proof Δ (provesAt q l (push a g))) :
    Proof Δ (provesAt q (unaryCell 1 (push a g) (push a (push b g)) l) (push a (push b g))) := by
  let v := push a (push b g)
  let x := unaryCell 1 (push a g) v l
  have e := dropTwo (Δ := Δ) a b g
  have eq : Proof Δ (.eq x (keepCell v l)) :=
    mapTwo .nodeCode (mapTwo .pairCode (.refl _) (mapTwo .pairCode
      (mapTwo .nodeCode (.refl _) e.symmEq) (.refl _))) (.refl _)
  exact cellIntro path ((insertedTest x v l _ _ (cellContext _ _ _ _ _) (cellLeft _ _ _ _ _)).intro
    (.conjIntro (rebuildTwo _ _ _) (.conjIntro eq (recover (transport (.refl _) e ok)))))

def insertedElim {q : Program 3} {x g : Term n} (h : Proof Δ (enabled insertedRule q x g)) :
    Proof Δ (.conj (.eq g (rejoin g)) (.conj (.eq x (keepCell g (lhs x)))
      (provesAt q (lhs x) (withoutSecond g)))) := by
  have e := (insertedTest x g (lhs x) _ _ (.conjLeft h) (.refl _)).elim (.conjRight h)
  have s := Proof.conjRight e
  have t := Proof.conjRight s
  exact .conjIntro (.conjLeft e) (.conjIntro (.conjLeft s) (enter (.conjRight t) (.conjLeft t)))

end TreeScan
end TimeTravelZF.Aux.Replay.Numeric.Internal
