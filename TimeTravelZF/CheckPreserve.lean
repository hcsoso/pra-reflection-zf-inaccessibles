import TimeTravelZF.CheckBirth

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}


namespace TreeScan.Travel.Inputs
open Script.Scan Anchor Lowering Exit Reindex Placement Funding
variable {s N g h x y t a b c d i j r u v z k m p l w pc xs frame deps arg ctx f batch out past pivot : Term n}

namespace Annotation

def guardMap (s s' f x t : Term n) :
    Proof Δ (.eq (.app guardP (args s f x t)) (.app guardP (args s' f x t))) := by
  have compareGuard (u : Term n) :
      Proof Δ (.eq (.app guardP (args u f x t)) (compareHead (hd f) (.numeral 8) .zero)) := by
    let ys := args u f x t
    have data : Proof Δ (.eq (.app (.proj 0) ys) (pair f (pair x t))) := .equation (.proj 0 ys)
    have form := (unaryComp .leftCode _ ys data).eqTrans (pairFields.left _ _)
    exact Orient.equalEq (firstEq form) (numeralEquation ys 8)
  exact (compareGuard s).eqTrans (compareGuard s').symmEq

def generalEval (N p s f x t : Term n) :
    Proof Δ (.eq (.app payload (args (world N p s) f x t))
      (.app (Test.code template) (values N p s (tl f) x t))) := by
  let ys := args (world N p s) f x t
  have data : Proof Δ (.eq (.app (.proj 0) ys) (pair f (pair x t))) := .equation (.proj 0 ys)
  have env : Proof Δ (.eq (.app (.proj 1) ys) (world N p s)) := .equation (.proj 1 ys)
  have first := (unaryComp .leftCode _ ys env).eqTrans (pairFields.left _ _)
  have rest := (unaryComp .rightCode _ ys env).eqTrans (pairFields.right _ _)
  have formula := (unaryComp .leftCode _ ys data).eqTrans (pairFields.left _ _)
  have info := (unaryComp .rightCode _ ys data).eqTrans (pairFields.right _ _)
  refine Proof.replaceArgs (f := Test.code template) (xs := argumentTerms ys fields)
    (ys := values N p s (tl f) x t) (.equation (.comp _ fields ys)) ?_
  intro i
  refine Fin.cases first (Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_
    (Fin.cases ?_ (Fin.cases ?_ (fun i => Fin.elim0 i)))))) i
  · exact (unaryComp .leftCode _ ys rest).eqTrans (pairFields.left _ _)
  · exact (unaryComp .rightCode _ ys rest).eqTrans (pairFields.right _ _)
  · exact moreEq formula
  · exact (unaryComp .leftCode _ ys info).eqTrans (pairFields.left _ _)
  · exact (unaryComp .rightCode _ ys info).eqTrans (pairFields.right _ _)

end Annotation

end TreeScan.Travel.Inputs

end TimeTravelZF.Aux.Replay.Numeric.Internal
