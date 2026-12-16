import TimeTravelZF.LinkRenameChildren

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}


namespace TreeScan.Travel.Inputs.Archive.Links
open Script.Scan Anchor Lowering Exit Reindex Placement Funding Annotation
variable {s N g h x y t a b c d i j r u v z k m p l w pc xs arg ctx f batch out past book log refs ann orig kids : Term n}

namespace Signature
variable {op : Program 2}
def fromNine (ih : Proof Δ (below op k (pair f r))) (fit : Proof Δ (Internal.lower r f))
    (hi : Proof Δ (Internal.lower (hd f) (.numeral 9))) :
    Proof Δ (compatible f (Rename.Target.entry op f r k)) := by
  refine casesOf (P := Internal.lower (.numeral 9) (hd f)) (Q := upper (.numeral 9) (hd f))
    (Internal.compare _ _) ?_ ?_
  · exact paired (PRA.under _ ih) (PRA.under _ fit) (PairRange.antisymm (PRA.under _ hi) assumeEq)
  · exact quantified (PRA.under _ ih) (PRA.under _ fit) (PairRange.strictBound assumeEq)

def fromEight (ih : Proof Δ (below op k (pair f r))) (fit : Proof Δ (Internal.lower r f))
    (hi : Proof Δ (Internal.lower (hd f) (.numeral 8))) :
    Proof Δ (compatible f (Rename.Target.entry op f r k)) := by
  refine casesOf (P := Internal.lower (.numeral 8) (hd f)) (Q := upper (.numeral 8) (hd f))
    (Internal.compare _ _) ?_ ?_
  · exact negative (PRA.under _ ih) (PRA.under _ fit) (PairRange.antisymm (PRA.under _ hi) assumeEq)
  · exact fromNine (PRA.under _ ih) (PRA.under _ fit) (PairRange.strictBound assumeEq)

def establish (ih : Proof Δ (below op k (pair f r))) : Proof Δ (claim op f r k) := by
  refine .impIntro ?_
  have fit : Proof (Internal.lower r f :: Δ) (Internal.lower r f) := assumeEq
  refine casesOf (P := Internal.lower (.numeral 7) (hd f)) (Q := upper (.numeral 7) (hd f))
    (Internal.compare _ _) (renamedAtom op r k assumeEq) ?_
  exact fromEight (PRA.under _ (PRA.under _ ih)) (PRA.under _ fit) (PairRange.strictBound assumeEq)

def next (ih : Proof Δ (below op k i)) : Proof Δ (below op k (.unary .succ i)) :=
  advance ih (establish ((mapTwo (Inputs.check (test op)) (PairRange.allPairs i) (.refl k)).eqTrans ih))

def all (op : Program 2) (k i : Term n) : Proof Δ (below op k i) := by
  let A := passes (test op) (.var 0) (rise k)
  have h : Proof Δ (.all A) := by
    refine .induction A (.eq _ _) ?_ ?_
    · simp only [A,passes,bad,Formula.instantiate,Formula.subst,Term.subst_binary,
        Term.subst_zero,dropRise,Term.subst,Fin.cases_zero]
      exact Inputs.empty (test op) k
    · simp only [A,passes,bad,atSuccessor,Formula.subst,Term.subst_binary,
        Term.subst_zero,stepRise,Term.subst,Fin.cases_zero]
      exact .impIntro (next (op := op) (k := rise k) (i := .var 0) assumeEq)
  unfold below passes bad
  simpa only [A,passes,bad,Formula.instantiate,Formula.subst,Term.subst_binary,
    Term.subst_zero,dropRise,Term.subst,Fin.cases_zero] using Proof.allElim i h

def rename (op : Program 2) (f i : Term n) :
    Proof Δ (compatible f (.binary (Commute.targetRename op) f i)) :=
  Links.join (earlier (all op (Rename.key f i) (.unary .succ (pair f f))) (withinSelf _) (withinSelf _))
    (formulaEq (Commute.launch op f i).symmEq)
end Signature

end TreeScan.Travel.Inputs.Archive.Links

end TimeTravelZF.Aux.Replay.Numeric.Internal
