import TimeTravelZF.CheckAnnotation

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}


namespace TreeScan.Travel.Inputs
open Script.Scan Anchor Lowering Exit Reindex Placement Funding
variable {s N g h x y t a b c d i j r u v z k m p l w pc xs arg ctx f batch out past : Term n}

namespace Annotation

def eval (N p s f x t : Term n) :
    Proof Δ (.eq (.app payload (args (world N p s) (neg f) x t))
      (.app (Test.code template) (values N p s f x t))) := by
  let ys := args (world N p s) (neg f) x t
  have data : Proof Δ (.eq (.app (.proj 0) ys) (pair (neg f) (pair x t))) := .equation (.proj 0 ys)
  have env : Proof Δ (.eq (.app (.proj 1) ys) (world N p s)) := .equation (.proj 1 ys)
  have first := (unaryComp .leftCode _ ys env).eqTrans (pairFields.left _ _)
  have rest := (unaryComp .rightCode _ ys env).eqTrans (pairFields.right _ _)
  have formula := (unaryComp .leftCode _ ys data).eqTrans (pairFields.left _ _)
  have info := (unaryComp .rightCode _ ys data).eqTrans (pairFields.right _ _)
  refine Proof.replaceArgs (f := Test.code template) (xs := argumentTerms ys fields)
    (ys := values N p s f x t) (.equation (.comp _ fields ys)) ?_
  intro i
  refine Fin.cases first (Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_
    (Fin.cases ?_ (Fin.cases ?_ (fun i => Fin.elim0 i)))))) i
  · exact (unaryComp .leftCode _ ys rest).eqTrans (pairFields.left _ _)
  · exact (unaryComp .rightCode _ ys rest).eqTrans (pairFields.right _ _)
  · exact (moreEq formula).eqTrans (tailEq _ _)
  · exact (unaryComp .leftCode _ ys info).eqTrans (pairFields.left _ _)
  · exact (unaryComp .rightCode _ ys info).eqTrans (pairFields.right _ _)

def accept (h : Proof Δ (claim N p s f x t)) :
    Proof Δ (row test (world N p s) (neg f) x t) := by
  have e : Proof Δ (template.subst (values N p s f x t)) := by rw [instantiate]; exact h
  exact Orient.selectYes (guardEq _ _ _ _) ((eval _ _ _ _ _ _).eqTrans ((Test.correct _ free).give e))

def extract (h : Proof Δ (row test (world N p s) (neg f) x t)) :
    Proof Δ (claim N p s f x t) := by
  rw [← instantiate]
  exact (Test.correct _ free).take ((Orient.selectYes (v := constNat 2 1)
    (guardEq _ _ _ _) (eval _ _ _ _ _ _)).symmEq.eqTrans h)

def choose (old : Proof Δ (aligned test (world N p s) g xs a)) (hit : Proof Δ (mem g (neg f))) :
    let t := pick g a (neg f)
    Proof Δ (Denials.chosen N p s g xs (keyDot t) (markDot t) (origin t) (keyData t)
      (markData t) (page t) (pivot t) (counter t) f (left t) (frame t) (deps t)) := by
  have matchRow := select old hit
  have h := extract (Proof.conjRight (Proof.conjRight matchRow))
  exact .conjIntro (search hit) (.conjIntro ((Proof.conjLeft matchRow).eqTrans
    (mapOne .succ (.conjLeft h))) (.conjRight h))

end Annotation

end TreeScan.Travel.Inputs

end TimeTravelZF.Aux.Replay.Numeric.Internal
