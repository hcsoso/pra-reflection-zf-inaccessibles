import TimeTravelZF.SchemaProgram
import TimeTravelZF.ArithmeticCodes

/-!
# From a translated term to a translated formula

In an atom the term on the left must use slot one and the term on the
right must use slot zero. Once both terms have been translated, the only
parameter that changes with formula depth is the index of omega. With k
parameters and initial code e, fix B = e + k and start the remaining allowance
r at e. The slot B − r starts at k, including when k = 0. An existential
quantifier decreases r and uses the new slot in its membership guard.
-/

set_option autoImplicit false

namespace TimeTravelZF.Arithmetic.Program
open Coding Stopping Schema
open ZF.Omega (value atom translate)

namespace ArithmeticTranslation

def Values (u : Program 1) : Prop :=
  ∀ t : Signed.Term, u.eval (Fin.cases t.code Fin.elim0) =
    pair (value 2 0 t).code (value 2 1 t).code

/-- Equality and membership use the same two tags as the corresponding
arithmetic atoms. The payload in ZF consists of the two fresh variables. -/
def atomProgram (u : Program 1) : Program 1 :=
  let t := leftCode.apply₁ pred
  let p := rightCode.apply₁ pred
  let l := rightCode.apply₁ (u.apply₁ (leftCode.apply₁ p))
  let r := leftCode.apply₁ (u.apply₁ (rightCode.apply₁ p))
  let test := nodeCode.apply₂ t (pairCode.apply₂ (constNat 1 1) (constNat 1 0))
  exP (exP (conjP l (conjP r test)))

private theorem pred_node (t p : Nat) : node t p - 1 = pair t p := rfl

theorem eval_atomProgram (u : Program 1) (h : Values u) (d : Signed.Atom) :
    (atomProgram u).eval (Fin.cases d.code Fin.elim0) = (atom d).code := by
  unfold Values at h
  cases d <;>
    simp only [atomProgram, Signed.Atom.code, atom, exP, conjP, app₁, app₂, eval_constNat,
      eval_nodeCode, eval_pairCode, eval_leftCode, eval_rightCode, eval_pred, pred_node,
      unpair_pair, h] <;> rfl

def step (u : Program 1) : Program 3 :=
  let i : Program 3 := .proj 0
  let t := pred.apply₁ (leftCode.apply₁ i)
  let r := rightCode.apply₁ i
  let tag := leftCode.apply₁ t
  let p := rightCode.apply₁ t
  let get := fun x y ↦ readTable.apply₃ i (.proj 1) (pairCode.apply₂ x y)
  let w := sub.apply₂ (.proj 2) r
  let guardP := nodeCode.apply₂ (constNat 3 1)
    (pairCode.apply₂ (constNat 3 0) (add.apply₂ w (constNat 3 1)))
  ifLt tag (constNat 3 1) ((atomProgram u).apply₁ p)
    (ifLt tag (constNat 3 2) (negP (get p r))
      (ifLt tag (constNat 3 3)
        (conjP (get (leftCode.apply₁ p) r) (get (rightCode.apply₁ p) r))
        (exP (conjP guardP (get p (pred.apply₁ r))))))

def entry (u : Program 1) (e r B : Nat) :=
  (paramCourse (step u)).eval (two (pair e r) B)

theorem entry_node (u : Program 1) (c p r B : Nat) :
    entry u (node c p) r B =
      if c < 1 then (atomProgram u).eval (Fin.cases p Fin.elim0)
      else if c < 2 then node 2 (entry u p r B)
      else if c < 3 then
        node 3 (pair (entry u (unpair p).1 r B) (entry u (unpair p).2 r B))
      else node 4 (node 3 (pair (node 1 (pair 0 (B - r + 1)))
        (entry u p (r - 1) B))) := by
  have ht := right_lt_node c p
  have ha := Nat.lt_of_le_of_lt (unpair_fst_le p) ht
  have hb := Nat.lt_of_le_of_lt (unpair_snd_le p) ht
  have get (x y : Nat) (lt : x < node c p) (le : y ≤ r) :=
    eval_readTable_param (step u) B (pair_lt lt le)
  unfold entry
  rw [eval_paramCourse]
  conv => lhs; arg 1; unfold step
  simp only [app₁, app₂, app₃, project, first₃, second₃, last₃, eval_leftCode,
    eval_rightCode, unpair_pair, eval_pred, pred_node, eval_sub, eval_nodeCode,
    eval_ifLt, eval_constNat, eval_pairCode, eval_add, negP, exP, conjP]
  rw [get p r ht (Nat.le_refl _), get _ r ha (Nat.le_refl _), get _ r hb (Nat.le_refl _),
    get p (r-1) ht (Nat.sub_le _ _)]

theorem entry_correct (u : Program 1) (h : Values u) (A : Signed.Formula) (r B : Nat)
    (fits : A.code ≤ r) (bound : r ≤ B) :
    entry u A.code r B = (translate (B - r) A).code := by
  induction A generalizing r with
  | atom d =>
    rw [Signed.Formula.code, entry_node, translate]
    exact eval_atomProgram u h d
  | neg A ih =>
    have le : A.code ≤ r := Nat.le_trans (Nat.le_of_lt (right_lt_node 1 A.code)) fits
    rw [Signed.Formula.code, entry_node, translate, ZF.Formula.code]
    exact congrArg (node 2) (ih r le bound)
  | conj A D ihA ihD =>
    have lt := right_lt_node 2 (pair A.code D.code)
    have le : pair A.code D.code ≤ r := Nat.le_trans (Nat.le_of_lt lt) fits
    have a := ihA r (Nat.le_trans (left_le_pair _ _) le) bound
    have d := ihD r (Nat.le_trans (right_le_pair _ _) le) bound
    simp only [Signed.Formula.code, translate, entry_node, unpair_pair, a, d]
    rfl
  | ex A ih =>
    have lt : A.code < r := Nat.lt_of_lt_of_le (right_lt_node 3 A.code) fits
    have child := ih (r - 1) (by omega) (by omega)
    rw [show B - (r - 1) = B - r + 1 by omega] at child
    rw [Signed.Formula.code, entry_node, translate, child]
    rfl

/-- Inputs are the number of parameter slots and the arithmetic formula code. -/
def bodyAt (u : Program 1) : Program 2 :=
  let e : Program 2 := .proj 1
  (paramCourse (step u)).apply₂ (pairCode.apply₂ e e) (add.apply₂ e (.proj 0))

theorem eval_bodyAt (u : Program 1) (h : Values u) (k : Nat) (A : Signed.Formula) :
    (bodyAt u).eval (two k A.code) = (translate k A).code := by
  have correct := entry_correct u h A A.code (A.code + k) (Nat.le_refl _) (by omega)
  rw [show A.code + k - A.code = k by omega] at correct
  simp only [bodyAt, app₂, project, first₂, last₂, eval_pairCode, eval_add]
  exact correct

def body (u : Program 1) : Program 1 :=
  (bodyAt u).apply₂ (constNat 1 1) (.proj 0)

theorem eval_body (u : Program 1) (h : Values u) (A : Signed.Formula) :
    (body u).eval (Fin.cases A.code Fin.elim0) = (translate 1 A).code :=
  eval_bodyAt u h 1 A

end ArithmeticTranslation
end TimeTravelZF.Arithmetic.Program
