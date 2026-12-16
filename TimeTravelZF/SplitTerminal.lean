import TimeTravelZF.InsertedKeep

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}


namespace TreeScan
open Script.Scan Lowering

def terminal (a b g : Term n) := Stock.cellTerm (.numeral 2) (joinCode 4 a b) g
  (clashCell a (deniedCtx a g)) (clashCell b (deniedCtx b g))

def terminalP (a b g : Program 3) := cellP 2 (fixed 4 (pairCode.apply₂ a b)) g
  (clashP a (nodeCode.apply₂ (fixed 8 a) g)) (clashP b (nodeCode.apply₂ (fixed 8 b) g))

def splitRule : Program 3 :=
  let a := leftCode.apply₁ argumentP
  let b := rightCode.apply₁ argumentP
  let no := fixed 8 (fixed 9 (pairCode.apply₂ a b))
  gate current (terminalP a b contextP)
    (gate (contextMember.apply₂ contextP a) (constNat 3 1)
      (gate (contextMember.apply₂ contextP b) (constNat 3 1)
        (contextMember.apply₂ contextP no)))

def splitFacts (x a b g : Term n) :=
  Formula.conj (.eq x (terminal a b g)) (.conj (present g a)
    (.conj (present g b) (present g (tagTerm 8 (targetJoin a b)))))

def clashBuild {k : Nat} {xs : Fin k → Term n} {p q : Program k} {a g : Term n}
    (u : Proof Δ (.eq (.app p xs) a)) (v : Proof Δ (.eq (.app q xs) g)) :
    Proof Δ (.eq (.app (clashP p q) xs) (clashCell a g)) :=
  buildCell 0 (fixedEq 0 u) v (numeralEquation xs 0) (numeralEquation xs 0)

def splitTest (x a b g y z : Term n)
    (ea : Proof Δ (.eq (.unary .leftCode (argument x)) a))
    (eb : Proof Δ (.eq (.unary .rightCode (argument x)) b))
    (eg : Proof Δ (.eq (ctx x) g)) :
    Tests Δ (input x y z) splitRule (splitFacts x a b g) := by
  let xs := input x y z
  have i := currentEq (Δ := Δ) x y z
  have v := (readCtx i).eqTrans eg
  have arg := argumentEq (Δ := Δ) x y z
  have l := (unaryComp .leftCode _ xs arg).eqTrans ea
  have r := (unaryComp .rightCode _ xs arg).eqTrans eb
  have pair := binaryComp .pairCode _ _ xs l r
  have left := clashBuild l (binaryComp .nodeCode _ _ xs (fixedEq 8 l) v)
  have right := clashBuild r (binaryComp .nodeCode _ _ xs (fixedEq 8 r) v)
  exact guardTest i (buildCell 2 (fixedEq 4 pair) v left right)
    (guardTest (binaryComp .contextMember _ _ xs v l) (oneEq xs)
      (guardTest (binaryComp .contextMember _ _ xs v r) (oneEq xs)
        (finalTest (binaryComp .contextMember _ _ xs v (fixedEq 8 (fixedEq 9 pair))))))

def terminalIntro {q : Program 3} (path : Includes splitRule q) {a b g : Term n}
    (l : Proof Δ (present g a)) (r : Proof Δ (present g b))
    (no : Proof Δ (present g (tagTerm 8 (targetJoin a b)))) :
    Proof Δ (provesAt q (terminal a b g) g) := by
  have arg : Proof Δ (.eq (argument (terminal a b g)) (.binary .pairCode a b)) :=
    cellArgument _ _ _ _ _ _
  exact cellIntro path ((splitTest (terminal a b g) a b g _ _
    ((mapOne .leftCode arg).eqTrans (pairFields.left _ _))
    ((mapOne .rightCode arg).eqTrans (pairFields.right _ _)) (cellContext _ _ _ _ _)).intro
      (.conjIntro (.refl _) (.conjIntro l (.conjIntro r no))))

def terminalElim {q : Program 3} {x g : Term n} (h : Proof Δ (enabled splitRule q x g)) :
    Proof Δ (splitFacts x (.unary .leftCode (argument x)) (.unary .rightCode (argument x)) g) :=
  (splitTest x _ _ g _ _ (.refl _) (.refl _) (.conjLeft h)).elim (.conjRight h)

end TreeScan
end TimeTravelZF.Aux.Replay.Numeric.Internal
