import TimeTravelZF.AxiomRows

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}


namespace TreeScan.Single
open Script.Scan Lowering

def one (a : Term n) := push a .zero
def keep (a g l : Term n) := unaryCell 1 (one a) g l
def item (x : Term n) := hd (argument x)

def rule : Program 3 :=
  let a := tagP argumentP
  let u := nodeCode.apply₂ a (.zero 3)
  gate current (cellP 1 (fixed 1 u) contextP leftP (.zero 3))
    (gate (contextMember.apply₂ contextP a) (constNat 3 1)
      (gate (contextOf.apply₁ leftP) u (.proj 1)))

def test (x a g l y z : Term n)
    (ea : Proof Δ (.eq (item x) a)) (eg : Proof Δ (.eq (ctx x) g))
    (el : Proof Δ (.eq (lhs x) l)) :
    Tests Δ (input x y z) rule (unaryConditions 1 x (one a) g l y a (one a)) := by
  let xs := input x y z
  have i := currentEq (Δ := Δ) x y z
  have v := (readCtx i).eqTrans eg
  have b := (leftEq x y z).eqTrans el
  have h := (firstEq (argumentEq x y z)).eqTrans ea
  have zero : Proof Δ (.eq (.app (.zero 3) xs) .zero) := .equation (.zero xs)
  have u := binaryComp .nodeCode _ _ xs h zero
  have left : Proof Δ (.eq (.app (.proj 1) xs) y) := .equation (.proj 1 xs)
  exact guardTest i (buildCell 1 (fixedEq 1 u) v b zero)
    (guardTest (binaryComp .contextMember _ _ xs v h) (oneEq xs)
      (guardTest (readCtx b) u (finalTest left)))

variable {q : Program 3} {x a g l : Term n}

def intro (path : Includes rule q) (mem : Proof Δ (present g a))
    (ok : Proof Δ (provesAt q l (one a))) : Proof Δ (provesAt q (keep a g l) g) := by
  have e : Proof Δ (.eq (argument (keep a g l)) (one a)) := cellArgument _ _ _ _ _ _
  have head := (mapOne .leftCode (mapOne .pred e)).eqTrans (headEq _ _)
  exact cellIntro path ((test (keep a g l) a g l _ _ head (cellContext _ _ _ _ _)
    (cellLeft _ _ _ _ _)).intro (.conjIntro (.refl _) (.conjIntro mem (recover ok))))

def elim (h : Proof Δ (enabled rule q x g)) :
    Proof Δ (.conj (.eq x (keep (item x) g (lhs x)))
      (.conj (present g (item x)) (provesAt q (lhs x) (one (item x))))) := by
  have u := (test x (item x) g (lhs x) _ _ (.refl _) (.conjLeft h) (.refl _)).elim (.conjRight h)
  have v := Proof.conjRight u
  have w := Proof.conjRight v
  exact .conjIntro (.conjLeft u) (.conjIntro (.conjLeft v) (enter (.conjRight w) (.conjLeft w)))

def rawAt (q : Program 3) (x g : Term n) := provesAt q (lowered x) g

def rawContext (h : Proof Δ (rawAt q x g)) : Proof Δ (.eq (ctx x) g) :=
  (lowerContext x).symmEq.eqTrans (Proof.conjLeft (recover h))

def weaken {p v : Program 2} {xs : Fin 2 → Term n} (path : Includes rule q)
    (e : Proof Δ (.eq (.app p xs) l)) (f : Proof Δ (.eq (.app v xs) g))
    (mem : Proof Δ (present g a)) (ok : Proof Δ (rawAt q l (one a))) :
    Proof Δ (rawAt q (.app (Source.weakenP p v) xs) g) := by
  have c := (unaryComp .rightCode _ xs (unaryComp .rightCode _ xs (firstEq e))).eqTrans
    (rawContext ok)
  have z := buildCell 1 (fixedEq 1 c) f e (numeralEquation xs 0)
  exact transport ((mapOne lowerCode z).eqTrans (lowerPass 1 (by decide) _ _ _))
    (.refl _) (intro path mem ok)

end TreeScan.Single
end TimeTravelZF.Aux.Replay.Numeric.Internal
