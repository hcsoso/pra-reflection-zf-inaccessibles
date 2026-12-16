import TimeTravelZF.MemberScope

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}


namespace TreeScan
open Script.Scan Lowering

def unaryCell (j : Nat) (a g l : Term n) := Stock.cellTerm .one (tagTerm j a) g l .zero

/-- The opcode determines which principal formula has to occur and
which context the single child must prove. -/
def unaryRule (j : Nat) (principal child : Program 2) : Program 3 :=
  gate current (cellP 1 (fixed j argumentP) contextP leftP (.zero 3))
    (gate (contextMember.apply₂ contextP (principal.apply₂ argumentP contextP)) (constNat 3 1)
      (gate (contextOf.apply₁ leftP) (child.apply₂ argumentP contextP) (.proj 1)))

def unaryConditions (j : Nat) (x a g l y f c : Term n) :=
  Formula.conj (.eq x (unaryCell j a g l))
    (.conj (present g f) (.conj (.eq (ctx l) c) (.eq y .one)))

def unaryTest (j : Nat) (principal child : Program 2) (x a g l y z f c : Term n)
    (ea : Proof Δ (.eq (argument x) a)) (eg : Proof Δ (.eq (ctx x) g))
    (el : Proof Δ (.eq (lhs x) l))
    (ef : Proof Δ (.eq (.binary principal a g) f))
    (ec : Proof Δ (.eq (.binary child a g) c)) :
    Tests Δ (input x y z) (unaryRule j principal child) (unaryConditions j x a g l y f c) := by
  let xs := input x y z
  have i := currentEq (Δ := Δ) x y z
  have u := (argumentEq x y z).eqTrans ea
  have v := (readCtx i).eqTrans eg
  have b := (leftEq x y z).eqTrans el
  have emptyArg : Proof Δ (.eq (.app (.zero 3) xs) .zero) := .equation (.zero xs)
  have left : Proof Δ (.eq (.app (.proj 1) xs) y) := .equation (.proj 1 xs)
  exact guardTest i (buildCell 1 (fixedEq j u) v b emptyArg)
    (guardTest (binaryComp .contextMember _ _ xs v ((binaryComp principal _ _ xs u v).eqTrans ef))
      (oneEq xs) (guardTest (readCtx b) ((binaryComp child _ _ xs u v).eqTrans ec) (finalTest left)))

def unaryIntro {j : Nat} {principal child : Program 2} {q : Program 3}
    (path : Includes (unaryRule j principal child) q) {a g l f c : Term n}
    (ef : Proof Δ (.eq (.binary principal a g) f))
    (ec : Proof Δ (.eq (.binary child a g) c))
    (mem : Proof Δ (present g f)) (ok : Proof Δ (provesAt q l c)) :
    Proof Δ (provesAt q (unaryCell j a g l) g) :=
  cellIntro path ((unaryTest j principal child (unaryCell j a g l) a g l _ _ f c
    (cellArgument _ _ _ _ _ _) (cellContext _ _ _ _ _) (cellLeft _ _ _ _ _) ef ec).intro
      (.conjIntro (.refl _) (.conjIntro mem (recover ok))))

def unaryElim {j : Nat} {principal child : Program 2} {q : Program 3} {x g f c : Term n}
    (h : Proof Δ (enabled (unaryRule j principal child) q x g))
    (ef : Proof Δ (.eq (.binary principal (argument x) g) f))
    (ec : Proof Δ (.eq (.binary child (argument x) g) c)) :
    Proof Δ (.conj (.eq x (unaryCell j (argument x) g (lhs x)))
      (.conj (present g f) (provesAt q (lhs x) c))) := by
  have u := (unaryTest j principal child x (argument x) g (lhs x) _ _ f c
    (.refl _) (.conjLeft h) (.refl _) ef ec).elim (.conjRight h)
  have t := Proof.conjRight u
  have v := Proof.conjRight t
  exact .conjIntro (.conjLeft u) (.conjIntro (.conjLeft t) (enter (.conjRight v) (.conjLeft v)))

end TreeScan
end TimeTravelZF.Aux.Replay.Numeric.Internal
