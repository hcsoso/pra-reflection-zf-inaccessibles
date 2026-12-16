import TimeTravelZF.LinkVaultSpecialSupportCheckSourceCopy

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}

namespace TreeScan.Travel.Agreement
open Script.Scan Grid Birth Anchor
variable {s N g h x y t a b c d i j r u v z k m p l w f q : Term n}

def cell : Program 2 :=
  let get := fun (p : Program 1) =>
    pred.apply₁ (Lists.lookup.apply₂ (p.apply₁ (Program.proj (n := 2) 1)) (.proj 0))
  pairCode.apply₂ (get leftCode) (get rightCode)

def cellEq (h : Proof Δ (slot g i x)) (p : Proof Δ (slot t i y)) :
    Proof Δ (.eq (.binary cell i (pair g t)) (pair x y)) := by
  let ys : Fin 2 → Term n := Fin.cases i (Fin.cases (pair g t) Fin.elim0)
  have idx : Proof Δ (.eq (.app (.proj 0) ys) i) := .equation (.proj 0 ys)
  have rows : Proof Δ (.eq (.app (.proj 1) ys) (pair g t)) := .equation (.proj 1 ys)
  have left := (unaryComp .leftCode _ ys rows).eqTrans (pairFields.left _ _)
  have right := (unaryComp .rightCode _ ys rows).eqTrans (pairFields.right _ _)
  exact binaryComp .pairCode _ _ ys
    ((unaryComp .pred _ ys ((binaryComp Lists.lookup _ _ ys left idx).eqTrans h)).eqTrans (predSucc _))
    ((unaryComp .pred _ ys ((binaryComp Lists.lookup _ _ ys right idx).eqTrans p)).eqTrans (predSucc _))

def shorter (g t : Term n) := Term.ternary .ifZero (.binary .sub (size t) (size g)) (size t) (size g)

def both (h : Proof Δ (slot g i x)) (p : Proof Δ (slot t i y)) :
    Proof Δ (Internal.lower (shorter g t) (.unary .succ i)) := by
  let z := Term.binary .sub (size t) (size g)
  refine casesOf (P := .eq z .zero) (Q := .eq z (.unary .succ (.unary .pred z))) (zeroCases z) ?_ ?_
  · exact replaceBound ((mapThree .ifZero assumeEq (.refl _) (.refl _)).eqTrans
      (zeroBranch _ _)).symmEq (.refl _) (PRA.under _ (inside p))
  · exact replaceBound ((mapThree .ifZero assumeEq (.refl _) (.refl _)).eqTrans
      (succBranch _ _ _)).symmEq (.refl _) (PRA.under _ (inside h))

def zipEq (g t : Term n) :
    Proof Δ (.eq (.binary Lists.zipEdges g t) (mapped cell (indices (shorter g t)) (pair g t))) := by
  let ys : Fin 2 → Term n := Fin.cases g (Fin.cases t Fin.elim0)
  have l : Proof Δ (.eq (.app (.proj 0) ys) g) := .equation (.proj 0 ys)
  have r : Proof Δ (.eq (.app (.proj 1) ys) t) := .equation (.proj 1 ys)
  have a := unaryComp Lists.size _ ys l
  have b := unaryComp Lists.size _ ys r
  exact binaryComp (Lists.transform cell) _ _ ys
    (unaryComp Lists.indices _ ys (ternaryComp .ifZero _ _ _ ys (binaryComp .sub _ _ ys b a) b a))
    (binaryComp .pairCode _ _ ys l r)

def zipHit (h : Proof Δ (slot g i x)) (p : Proof Δ (slot t i y)) :
    Proof Δ (mem (.binary Lists.zipEdges g t) (pair x y)) :=
  (mapTwo Lists.member (zipEq _ _) (cellEq h p).symmEq).eqTrans
    (.impElim ((mapLaw cell).prove (mapRules _) _ _ _) (indexMem (both h p)))

def shiftHit (m : Term n) (h : Proof Δ (slot g i x)) :
    Proof Δ (slot (shift g m) i (plus m x)) := by
  let ys : Fin 2 → Term n := Fin.cases x (Fin.cases m Fin.elim0)
  have e := binaryComp (Δ := Δ) .add (.proj 1) (.proj 0) ys
    (.equation (.proj 1 ys)) (.equation (.proj 0 ys))
  exact (mappedSlot _ m h).eqTrans (mapOne .succ e)

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
