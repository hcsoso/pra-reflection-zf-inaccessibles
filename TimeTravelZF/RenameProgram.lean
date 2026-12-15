import TimeTravelZF.ProgramEval
import TimeTravelZF.IndexRename
import TimeTravelZF.PairBounds
import TimeTravelZF.ParamCourse
import TimeTravelZF.SetCodes

/-!
# Renaming in coded ZF formulas

The same subformula can occur below different numbers of binders. Thus a table
indexed by subformula code alone could give the wrong answer. Store an entry
at the pair of that code and a decreasing allowance r. With initial allowance
B the binder depth is B − r. Under a quantifier we decrease r by one.
Both requests at a conjunction use the current r. All lookups therefore have
strictly smaller indices, even when the two subformulas coincide.
-/

set_option autoImplicit false

namespace TimeTravelZF.Arithmetic.Program
open Coding Stopping ZF

namespace Renaming

/-- The fixed parameter stores the initial allowance and the data of the
index substitution. The changing index stores the formula and remaining allowance. -/
def step (s : Program 2) : Program 3 :=
  let i : Program 3 := .proj 0
  let k : Program 3 := .proj 2
  let t := pred.apply₁ (leftCode.apply₁ i)
  let r := rightCode.apply₁ i
  let tag := leftCode.apply₁ t
  let p := rightCode.apply₁ t
  let a := leftCode.apply₁ p
  let b := rightCode.apply₁ p
  let depth := sub.apply₂ (leftCode.apply₁ k) r
  let act := fun x ↦ (underBinders s).apply₃ x depth (rightCode.apply₁ k)
  let get := fun x y ↦ readTable.apply₃ i (.proj 1) (pairCode.apply₂ x y)
  nodeCode.apply₂ tag
    (ifLt tag (constNat 3 2) (pairCode.apply₂ (act a) (act b))
      (ifLt tag (constNat 3 3) (get p r)
        (ifLt tag (constNat 3 4) (pairCode.apply₂ (get a r) (get b r))
          (get p (pred.apply₁ r)))))

def entry (s : Program 2) (t r B b : Nat) : Nat :=
  (paramCourse (step s)).eval (two (pair t r) (pair B b))

private theorem pred_node (c p : Nat) : node c p - 1 = pair c p := rfl

theorem entry_node (s : Program 2) (c p r B b : Nat) :
    entry s (node c p) r B b =
      node c (if c < 2 then
        pair (indexMap s (B-r) b (unpair p).1) (indexMap s (B-r) b (unpair p).2)
      else if c < 3 then entry s p r B b
      else if c < 4 then
        pair (entry s (unpair p).1 r B b) (entry s (unpair p).2 r B b)
      else entry s p (r-1) B b) := by
  have ht := right_lt_node c p
  have ha := Nat.lt_of_le_of_lt (unpair_fst_le p) ht
  have hb := Nat.lt_of_le_of_lt (unpair_snd_le p) ht
  have get (x y : Nat) (lt : x < node c p) (le : y ≤ r) :=
    eval_readTable_param (step s) (pair B b) (pair_lt lt le)
  unfold entry
  rw [eval_paramCourse]
  conv => lhs; arg 1; unfold step
  simp only [app₁, app₂, app₃, project, first₃, second₃, last₃, eval_leftCode,
    eval_rightCode, unpair_pair, eval_pred, pred_node, eval_sub, eval_nodeCode,
    eval_ifLt, eval_constNat, eval_pairCode, eval_underBinders]
  rw [get p r ht (Nat.le_refl _), get _ r ha (Nat.le_refl _), get _ r hb (Nat.le_refl _),
    get p (r-1) ht (Nat.sub_le _ _)]

theorem entry_correct (s : Program 2) (A : Formula) (B b r : Nat)
    (fits : A.code ≤ r) (bound : r ≤ B) :
    entry s A.code r B b = (A.rename (indexMap s (B-r) b)).code := by
  induction A generalizing r with
  | eq i j | mem i j =>
    simp only [Formula.code, Formula.rename, entry_node, unpair_pair]
    rfl
  | neg A ih =>
    have lt := right_lt_node 2 A.code
    have le : A.code ≤ r := Nat.le_trans (Nat.le_of_lt lt) fits
    rw [Formula.code, entry_node, Formula.rename, Formula.code]
    exact congrArg (node 2) (ih r le bound)
  | conj A D ihA ihD =>
    have lt := right_lt_node 3 (pair A.code D.code)
    have le : pair A.code D.code ≤ r := Nat.le_trans (Nat.le_of_lt lt) fits
    have a := ihA r (Nat.le_trans (left_le_pair _ _) le) bound
    have d := ihD r (Nat.le_trans (right_le_pair _ _) le) bound
    simp only [Formula.code, Formula.rename, entry_node, unpair_pair, a, d]
    rfl
  | ex A ih =>
    have lt : A.code < r := Nat.lt_of_lt_of_le (right_lt_node 4 A.code) fits
    have child := ih (r - 1) (by omega) (by omega)
    rw [show B - (r - 1) = B - r + 1 by omega, indexMap_succ] at child
    rw [Formula.code, entry_node, Formula.rename, Formula.code]
    exact congrArg (node 4) child

end Renaming

/-- The two inputs are the formula code and the data for the free-index map. -/
def formulaRename (s : Program 2) : Program 2 :=
  (paramCourse (Renaming.step s)).apply₂ (pairCode.apply₂ (.proj 0) (.proj 0)) pairCode

theorem eval_formulaRename (s : Program 2) (A : Formula) (b : Nat) :
    (formulaRename s).eval (two A.code b) =
      (A.rename (fun i ↦ s.eval (two i b))).code := by
  have h := Renaming.entry_correct s A A.code b A.code (Nat.le_refl _) (Nat.le_refl _)
  rw [Nat.sub_self, indexMap_zero] at h
  rw [formulaRename, app₂, app₂, project, first₂, eval_pairCode, eval_pairCode]
  exact h

def formulaLift : Program 1 := (formulaRename liftIndex).apply₂ (.proj 0) (.zero 1)

theorem eval_formulaLift (A : Formula) :
    formulaLift.eval (Fin.cases A.code Fin.elim0) = A.lift.code :=
  eval_formulaRename liftIndex A 0

def formulaInstantiate : Program 2 := formulaRename instantiateIndex

theorem eval_formulaInstantiate (A : Formula) (j : Nat) :
    formulaInstantiate.eval (two A.code j) = (A.instantiate j).code := by
  rw [formulaInstantiate, eval_formulaRename,
    show (fun i ↦ instantiateIndex.eval (two i j)) = ZF.push j id from
      funext (fun i ↦ eval_instantiateIndex i j)]
  rfl

end TimeTravelZF.Arithmetic.Program
