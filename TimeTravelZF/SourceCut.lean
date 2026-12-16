import TimeTravelZF.TreeDispatch

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}


namespace TreeScan
open Script.Scan ZF.Bisimulation

def rendered (a : Term n) := Term.unary (Source.render templates) a
def translated (g : Term n) := Term.unary (Source.ctx templates) g

def sourceCutEq (p g l r : Term n) :
    Proof Δ (.eq (addressFormula 10 p g l r)
      (cutCell (rendered (firstParam p)) (translated g) l r)) := by
  let a := firstParam p
  let b := Term.binary .pairCode l r
  let xs := input a g b
  have lr : Proof Δ (.eq (.app (.proj 2) xs) b) := .equation (.proj 2 xs)
  have formula := unaryComp (Δ := Δ) (Source.render templates) (.proj 0) xs (.equation (.proj 0 xs))
  have context := unaryComp (Δ := Δ) (Source.ctx templates) (.proj 1) xs (.equation (.proj 1 xs))
  exact buildCell 3 (fixedEq 2 formula) context
    ((unaryComp .leftCode _ xs lr).eqTrans (pairFields.left _ _))
    ((unaryComp .rightCode _ xs lr).eqTrans (pairFields.right _ _))

def sourceCut {q : Program 3} (path : Includes cutRule q) (p g l r : Term n)
    (left : Proof Δ (provesAt q l (push (rendered (firstParam p)) (translated g))))
    (right : Proof Δ (provesAt q r (deniedCtx (rendered (firstParam p)) (translated g)))) :
    Proof Δ (provesAt q (addressFormula 10 p g l r) (translated g)) :=
  transport (sourceCutEq p g l r) (.refl _) (cut path left right)

def compiledCut {q : Program 3} (path : Includes cutRule q) (k p d g stack : Term n)
    (left : Proof Δ (provesAt q (hd stack) (push (rendered (firstParam p)) (translated g))))
    (right : Proof Δ (provesAt q (hd (tl stack))
      (deniedCtx (rendered (firstParam p)) (translated g)))) :
    Proof Δ (provesAt q (outputs (executableBranches 10) (atFrame k p d g) stack) (translated g)) :=
  transport (addressEq 10 (by decide) k p d g stack) (.refl _) (sourceCut path p g _ _ left right)

end TreeScan
end TimeTravelZF.Aux.Replay.Numeric.Internal
