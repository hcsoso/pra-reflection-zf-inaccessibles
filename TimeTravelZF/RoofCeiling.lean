import TimeTravelZF.RoofLoop

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}


namespace TreeScan.Travel.Birth
open Script.Scan Grid
variable {s N g h x y t a b c d i j r u v : Term n}

def below (s : Term n) := snd (diagram s)
def amount (s : Term n) := fst (controls s)
def pin (s : Term n) := snd (controls s)
def ceilingsAt (s x : Term n) := Term.ternary ceilings (dots s) (below s) x

def above : Program 2 :=
  let ds := leftCode.apply₁ (Program.proj (n := 2) 1)
  let dx := rightCode.apply₁ (Program.proj (n := 2) 1)
  andP (roofFlag.apply₁ (Lists.lookup.apply₂ ds (.proj 0)))
    (Lists.member.apply₂ (leftCode.apply₁ dx)
      (pairCode.apply₂ (rightCode.apply₁ dx) (.proj 0)))

def isRoof (h : Proof Δ (slot (dots s) i a)) (e : Proof Δ (.eq (fst a) .one)) :
    Proof Δ (.eq (.unary roofFlag (.binary Lists.lookup (dots s) i)) .one) := by
  let ys : Fin 1 → Term n := Fin.cases (.binary Lists.lookup (dots s) i) Fin.elim0
  have p := (Proof.equation (Δ := Δ) (.proj 0 ys)).eqTrans h
  exact takeSucc _ _ _ ys p ((unaryComp .leftCode _ ys
    ((unaryComp .pred _ ys p).eqTrans (predSucc _))).eqTrans e)

def passesAbove (h : Proof Δ (slot (dots s) i a)) (e : Proof Δ (.eq (fst a) .one))
    (edge : Proof Δ (mem (below s) (pair x i))) :
    Proof Δ (passes above i (pair (dots s) (pair (below s) x))) := by
  let ys : Fin 2 → Term n := Fin.cases i (Fin.cases (pair (dots s) (pair (below s) x)) Fin.elim0)
  have idx : Proof Δ (.eq (.app (.proj 0) ys) i) := .equation (.proj 0 ys)
  have args : Proof Δ (.eq (.app (.proj 1) ys) (pair (dots s) (pair (below s) x))) :=
    .equation (.proj 1 ys)
  have ds := (unaryComp .leftCode _ ys args).eqTrans (pairFields.left _ _)
  have dx := (unaryComp .rightCode _ ys args).eqTrans (pairFields.right _ _)
  have down := (unaryComp .leftCode _ ys dx).eqTrans (pairFields.left _ _)
  have base := (unaryComp .rightCode _ ys dx).eqTrans (pairFields.right _ _)
  have roof := (unaryComp roofFlag _ ys (binaryComp Lists.lookup _ _ ys ds idx)).eqTrans (isRoof h e)
  have yes := (binaryComp Lists.member _ _ ys down (binaryComp .pairCode _ _ ys base idx)).eqTrans edge
  exact Orient.selectYes roof yes

def ceiling (h : Proof Δ (slot (dots s) i a)) (e : Proof Δ (.eq (fst a) .one))
    (edge : Proof Δ (mem (below s) (pair x i))) : Proof Δ (mem (ceilingsAt s x) i) := by
  let ys := input (dots s) (below s) x
  have ds : Proof Δ (.eq (.app (.proj 0) ys) (dots s)) := .equation (.proj 0 ys)
  have down : Proof Δ (.eq (.app (.proj 1) ys) (below s)) := .equation (.proj 1 ys)
  have base : Proof Δ (.eq (.app (.proj 2) ys) x) := .equation (.proj 2 ys)
  have eq := binaryComp (Lists.selectBy above) _ _ ys
    (unaryComp Lists.indices _ ys (unaryComp Lists.size _ ys ds))
    (binaryComp .pairCode _ _ ys ds (binaryComp .pairCode _ _ ys down base))
  exact changeMem eq (selected (passesAbove h e edge) (indexMem (inside h)))

def inhabited (h : Proof Δ (mem g i)) : Proof Δ (nonzeroTerm g) :=
  .impIntro (.impElim (nilFalse i) (changeMem (Proof.symmEq assumeEq) (PRA.under _ h)))

def permits (s x : Term n) :=
  Formula.imp (.eq (amount s) .one)
    (.imp (nonzeroTerm (pin s)) (mem (below s) (pair x (.unary .pred (pin s)))))

structure DrawReady (Δ : List (Formula n)) (s x : Term n) where
  base : Proof Δ (Internal.lower (count s) (.unary .succ x))
  ceiling : Proof Δ (nonzeroTerm (ceilingsAt s x))
  available : Proof Δ (nonzeroTerm (amount s))
  allowed : Proof Δ (permits s x)

def fromEdge (base : Proof Δ (slot (dots s) x b)) (top : Proof Δ (slot (dots s) i a))
    (flag : Proof Δ (.eq (fst a) .one)) (edge : Proof Δ (mem (below s) (pair x i)))
    (budget : Proof Δ (nonzeroTerm (amount s))) (pinOk : Proof Δ (permits s x)) :
    DrawReady Δ s x :=
  ⟨inside base,inhabited (ceiling top flag edge),budget,pinOk⟩

end TreeScan.Travel.Birth

end TimeTravelZF.Aux.Replay.Numeric.Internal
