import TimeTravelZF.TreeDouble

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}


namespace TreeScan
open Script.Scan

def doubleStack (p d g t : Term n) :=
  push (frame (.unary .rightCode p) d (push (firstParam p) g)) t

def doubleFacts (k p d g t : Term n)
    (live : Proof Δ (nonzeroTerm (.binary (checkerBranches 9) (atFrame k p d g) t))) :
    Proof Δ (.conj (present g (negCode (negCode (firstParam p))))
      (.eq (.binary (checkerBranches 9) (atFrame k p d g) t)
        (.unary .succ (doubleStack p d g t)))) := by
  let xs : Fin 2 → Term n := Fin.cases (atFrame k p d g) (Fin.cases t Fin.elim0)
  have x : Proof Δ (.eq (.app (.proj 0) xs) (atFrame k p d g)) := .equation (.proj 0 xs)
  have tail : Proof Δ (.eq (.app (.proj 1) xs) t) := .equation (.proj 1 xs)
  have a : Proof Δ (.eq (.app Source.headP xs) (firstParam p)) := headParam _ _ _ _ _
  have param : Proof Δ (.eq (.app Source.param xs) p) := paramEq _ _ _ _ _
  have c : Proof Δ (.eq (.app Source.gammaP xs) g) := gammaEq _ _ _ _ _
  have fields := (unaryComp .rightCode _ xs x).eqTrans (pairFields.right _ _)
  have depth := (unaryComp .leftCode _ xs fields).eqTrans (pairFields.left _ _)
  have l := frameBuild (unaryComp .rightCode _ xs param) depth (binaryComp .nodeCode _ _ xs a c)
  have stack := unaryComp .succ _ xs (binaryComp .nodeCode _ _ xs l tail)
  have gated := guardValue (binaryComp .contextMember _ _ xs c (fixedEq 2 (fixedEq 2 a))) stack
  have eq := ternaryComp .ifZero _ (.zero 2) _ xs (unaryComp ArityProgram.setArity _ xs a)
    (.equation (.zero xs)) gated
  have first := eq.eqTrans (passLive (needLive (liveEq eq live)))
  have h := guardFacts (liveEq first live)
  exact .conjIntro (.conjLeft h) (first.eqTrans (.conjRight h))

def renderTwice (a : Term n) :
    Proof Δ (.eq (rendered (negCode (negCode a))) (twice (rendered a))) :=
  (renderNeg _).eqTrans (mapTwo .nodeCode (.refl _) (renderNeg _))

def sourceUnaryEq (j : Nat) (a g l : Term n) :
    Proof Δ (.eq (.ternary (Source.unary ZF.Bisimulation.templates j) a g l)
      (unaryCell j (rendered a) (translated g) l)) := by
  let xs := input a g l
  have u := unaryComp (Δ := Δ) (Source.render ZF.Bisimulation.templates) (.proj 0) xs
    (.equation (.proj 0 xs))
  have v := unaryComp (Δ := Δ) (Source.ctx ZF.Bisimulation.templates) (.proj 1) xs
    (.equation (.proj 1 xs))
  have left : Proof Δ (.eq (.app (.proj 2) xs) l) := .equation (.proj 2 xs)
  exact buildCell 1 (fixedEq j u) v left (numeralEquation xs 0)

end TreeScan
end TimeTravelZF.Aux.Replay.Numeric.Internal
