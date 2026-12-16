import TimeTravelZF.TreeMember

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}


namespace TreeScan
open Lowering Script.Scan

def clashCell (a g : Term n) := Stock.cellTerm .zero (tagTerm 0 a) g .zero .zero

def clashRule : Program 3 :=
  gate current (clashP argumentP contextP)
    (gate (contextMember.apply₂ contextP argumentP) (constNat 3 1)
      (contextMember.apply₂ contextP (fixed 8 argumentP)))

def clashConditions (x a g : Term n) :=
  Formula.conj (.eq x (clashCell a g)) (.conj (present g a) (present g (tagTerm 8 a)))

def clashTest (x a g y z : Term n)
    (ea : Proof Δ (.eq (argument x) a)) (eg : Proof Δ (.eq (ctx x) g)) :
    Tests Δ (input x y z) clashRule (clashConditions x a g) := by
  let xs := input x y z
  have i := currentEq (Δ := Δ) x y z
  have u := (argumentEq x y z).eqTrans ea
  have v := (readCtx i).eqTrans eg
  have zero := numeralEquation (Δ := Δ) xs 0
  exact guardTest i (buildCell 0 (fixedEq 0 u) v zero zero)
    (guardTest (binaryComp .contextMember _ _ xs v u) (oneEq xs)
      (finalTest (binaryComp .contextMember _ _ xs v (fixedEq 8 u))))

def clash {q : Program 3} (path : Includes clashRule q) {a g : Term n}
    (yes : Proof Δ (present g a)) (no : Proof Δ (present g (tagTerm 8 a))) :
    Proof Δ (provesAt q (clashCell a g) g) :=
  cellIntro path ((clashTest (clashCell a g) a g _ _ (cellArgument _ _ _ _ _ _)
    (cellContext _ _ _ _ _)).intro (.conjIntro (.refl _) (.conjIntro yes no)))

def clashElim {q : Program 3} {x g : Term n} (h : Proof Δ (enabled clashRule q x g)) :
    Proof Δ (clashConditions x (argument x) g) :=
  (clashTest x (argument x) g _ _ (.refl _) (.conjLeft h)).elim (.conjRight h)

open ZF.Bisimulation

def sourceClashEq (p g : Term n) : Proof Δ (.eq (.binary (Source.clash templates) p g)
    (clashCell (rendered p) (translated g))) := by
  let xs : Fin 2 → Term n := Fin.cases p (Fin.cases g Fin.elim0)
  have zero := numeralEquation (Δ := Δ) xs 0
  exact buildCell 0 (fixedEq 0 (unaryComp (Source.render templates) (.proj 0) xs
    (.equation (.proj 0 xs)))) (unaryComp (Source.ctx templates) (.proj 1) xs
      (.equation (.proj 1 xs))) zero zero

def compiledClash {q : Program 3} (path : Includes clashRule q) (k p d g stack : Term n)
    (yes : Proof Δ (present (translated g) (rendered p)))
    (no : Proof Δ (present (translated g) (tagTerm 8 (rendered p)))) :
    Proof Δ (provesAt q (outputs (executableBranches 0) (atFrame k p d g) stack) (translated g)) :=
  transport ((addressEq 0 (by decide) k p d g stack).eqTrans (sourceClashEq p g))
    (.refl _) (clash path yes no)

end TreeScan
end TimeTravelZF.Aux.Replay.Numeric.Internal
