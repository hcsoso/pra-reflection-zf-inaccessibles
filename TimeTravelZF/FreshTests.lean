import TimeTravelZF.FreshCell

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}


namespace TreeScan.Fresh
open Lowering Script.Scan

def bP := fixed 4 (constNat 3 0)
def eP := fixed 10 bP

def keepRule : Program 3 :=
  gate current (cellP 1 (fixed 1 argumentP)
    (nodeCode.apply₂ bP (nodeCode.apply₂ eP argumentP)) leftP (.zero 3))
    (gate (contextOf.apply₁ leftP) argumentP (.proj 1))

def leafRule : Program 3 :=
  let g := bodyP contextP
  gate current (cellP 0 (fixed 21 (constNat 3 0))
    (nodeCode.apply₂ (fixed 8 eP) g) (.zero 3) (.zero 3)) (constNat 3 1)

def keepTest (x u l y z : Term n) (eu : Proof Δ (.eq (argument x) u))
    (el : Proof Δ (.eq (lhs x) l)) :
    Tests Δ (input x y z) keepRule
      (.conj (.eq x (keep u l)) (.conj (.eq (ctx l) u) (.eq y .one))) := by
  let xs := input x y z
  have i := currentEq (Δ := Δ) x y z
  have a := (argumentEq x y z).eqTrans eu
  have b := fixedEq 4 (numeralEquation (Δ := Δ) xs 0)
  have v := binaryComp .nodeCode _ _ xs b (binaryComp .nodeCode _ _ xs (fixedEq 10 b) a)
  have c := (leftEq x y z).eqTrans el
  have zero : Proof Δ (.eq (.app (.zero 3) xs) .zero) := .equation (.zero xs)
  have left : Proof Δ (.eq (.app (.proj 1) xs) y) := .equation (.proj 1 xs)
  exact guardTest i (buildCell 1 (fixedEq 1 a) v c zero)
    (guardTest (readCtx c) a (finalTest left))

def leafTest (x g y z : Term n) (eg : Proof Δ (.eq (tl (ctx x)) g)) :
    Tests Δ (input x y z) leafRule (.conj (.eq x (leaf g)) (.eq .one .one)) := by
  let xs := input x y z
  have i := currentEq (Δ := Δ) x y z
  have a := (moreEq (readCtx i)).eqTrans eg
  have c := numeralEquation (Δ := Δ) xs 0
  have b := fixedEq 8 (fixedEq 10 (fixedEq 4 c))
  have zero : Proof Δ (.eq (.app (.zero 3) xs) .zero) := .equation (.zero xs)
  exact guardTest i (buildCell 0 (fixedEq 21 c) (binaryComp .nodeCode _ _ xs b a) zero zero)
    (finalTest (oneEq xs))

variable {q : Program 3} {g x u l : Term n}

def keepIntro (path : Includes keepRule q) (h : Proof Δ (provesAt q l u)) :
    Proof Δ (provesAt q (keep u l) (extension u)) :=
  cellIntro path ((keepTest (keep u l) u l _ _ (cellArgument _ _ _ _ _ _) (cellLeft _ _ _ _ _)).intro
    (.conjIntro (.refl _) (recover h)))

def keepElim (h : Proof Δ (enabled keepRule q x g)) :
    Proof Δ (.conj (.eq x (keep (argument x) (lhs x)))
      (.conj (.eq g (extension (argument x))) (provesAt q (lhs x) (argument x)))) := by
  have v := (keepTest x (argument x) (lhs x) _ _ (.refl _) (.refl _)).elim (.conjRight h)
  have e := Proof.conjLeft v
  have c := Proof.conjRight v
  exact .conjIntro e (.conjIntro ((Proof.conjLeft h).symmEq.eqTrans
    ((ctxMap e).eqTrans (cellContext _ _ _ _ _))) (enter (.conjRight c) (.conjLeft c)))

def leafIntro (path : Includes leafRule q) (g : Term n) :
    Proof Δ (provesAt q (leaf g) (deniedCtx banks g)) := by
  have c : Proof Δ (.eq (ctx (leaf g)) (deniedCtx banks g)) := cellContext _ _ _ _ _
  have e := (mapOne .rightCode (mapOne .pred c)).eqTrans (tailEq _ _)
  exact cellIntro path ((leafTest (leaf g) g _ _ e).intro (.conjIntro (.refl _) (.refl _)))

def leafElim (h : Proof Δ (enabled leafRule q x g)) :
    Proof Δ (.conj (.eq x (leaf (tl g))) (.eq g (deniedCtx banks (tl g)))) := by
  have c := Proof.conjLeft h
  have t := mapOne .rightCode (mapOne .pred c)
  have e := Proof.conjLeft ((leafTest x (tl g) _ _ t).elim (.conjRight h))
  exact .conjIntro e (c.symmEq.eqTrans ((ctxMap e).eqTrans (cellContext _ _ _ _ _)))

end TreeScan.Fresh
end TimeTravelZF.Aux.Replay.Numeric.Internal
