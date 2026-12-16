import TimeTravelZF.ArchiveLists

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}


namespace TreeScan.Travel.Inputs.Archive
open Script.Scan Anchor Lowering Exit Reindex Placement Funding Annotation
variable {s N g h x y t a b c d i j r u v z k m p l w pc xs arg ctx f batch out past : Term n}

def tagShape (e : Proof Δ (.eq (hd f) (.numeral 8))) :
    Proof Δ (.eq f (neg (tl f))) := by
  have live : Proof Δ (nonzeroTerm f) := by
    refine .impIntro (.impElim (.succNotZero (.numeral 7)) ?_)
    exact (PRA.under _ e.symmEq).eqTrans ((mapOne .leftCode
      ((mapOne .pred assumeEq).eqTrans predZero)).eqTrans leftZero)
  exact (PairRange.nonempty live).symmEq.eqTrans (mapTwo .nodeCode e (.refl _))

def other (s x t : Term n) (ne : Proof Δ (Formula.eq f (neg (tl f))).neg) :
    Proof Δ (row Annotation.test s f x t) := by
  let ys := args s f x t
  have data : Proof Δ (.eq (.app (.proj 0) ys) (pair f (pair x t))) := .equation (.proj 0 ys)
  have form := (unaryComp .leftCode _ ys data).eqTrans (pairFields.left _ _)
  have miss : Proof Δ (Formula.eq (hd f) (.numeral 8)).neg :=
    .impIntro (.impElim (PRA.under _ ne) (tagShape assumeEq))
  exact Orient.selectNo (Orient.equalNo (firstEq form) (numeralEquation ys 8) miss) (oneEq ys)

/-- The metadata for a carried denial is determined by the caller's page
and key. Nonnegative inputs ignore this metadata. -/
def moved (a u t : Term n) :=
  encode (plus (width u) (keyDot t)) (plus (width u) (markDot t)) (origin t)
    (copy (keyData t) (width u) (cap a)) (copy (markData t) (width u) (cap a))
    (Annotation.page t) (Annotation.pivot t) (counter t) (Annotation.left t)
    (Annotation.frame t) (Annotation.deps t)

variable {key : Term n}

def carryNeg (call : Proof Δ (Denials.usable N p s y z j a d u v key f l))
    (arg : Proof Δ (row Annotation.test (world N p s) (neg h) x t))
    (e : Proof Δ (.eq f (neg h))) :
    Proof Δ (row Annotation.test (world N p (result s a d u v j z))
      (neg h) (.binary sendCode x (.unary .succ j)) (moved a u t)) := by
  have payload := extract arg
  have bound := replaceBound (mapOne gradeCode e.symmEq) (.refl _) (Denials.direct h)
  have next := Denials.transfer (Proof.conjRight payload) call bound
  have data := (mapTwo sendCode (Proof.conjLeft payload) (.refl (.unary .succ j))).eqTrans
    (Denials.send (Exit.branch (counter t) (Annotation.frame t)) (Annotation.deps t) call)
  exact Inputs.change (.refl _) data.symmEq (.refl _)
    (accept (construct (Annotation.frame t) (Annotation.deps t) next))

def carry (call : Proof Δ (Denials.usable N p s y z j a d u v key f l))
    (arg : Proof Δ (row Annotation.test (world N p s) f x t)) :
    Proof Δ (row Annotation.test (world N p (result s a d u v j z))
      f (.binary sendCode x (.unary .succ j)) (moved a u t)) := by
  let P := Formula.eq f (neg (tl f))
  refine Orient.split P ?_ (other _ _ _ (.logical (.premise .zero)))
  have e : Proof (P :: Δ) P := assumeEq
  exact Inputs.change e.symmEq (.refl _) (.refl _)
    (carryNeg (PRA.under _ call) (Inputs.change e (.refl _) (.refl _) (PRA.under _ arg)) e)

end TreeScan.Travel.Inputs.Archive

end TimeTravelZF.Aux.Replay.Numeric.Internal
