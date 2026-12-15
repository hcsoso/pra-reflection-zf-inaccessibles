import TimeTravelZF.FixedZF
import TimeTravelZF.ParamCourse
import TimeTravelZF.PairBounds

/-!
# Primitive recursive translation of arithmetic terms

A term occurs in a formula that compares two values. Only result slots zero
and one are ever requested, so each entry returns both codes. The initial
offset is two. Under an operation the offset increases by the number of its
fresh variables and the remaining allowance decreases by the same amount.
-/

set_option autoImplicit false

namespace TimeTravelZF.Arithmetic.Program

open Coding (node pair unpair)
open Stopping (two three)
open Schema

namespace ValueProgram

/-- Keep the fixed graphs symbolic during the recursion proof. -/
structure Graphs where
  zero : Nat → ZF.Formula
  succ : Nat → ZF.Formula
  add : Nat → ZF.Formula
  mul : Nat → ZF.Formula

variable (G : Graphs)

/-- The two operands occupy slots one and zero. The output slot in the fixed
arithmetic graph has already been shifted past the two new binders. -/
private def binaryP (left right : Program 3) (graph : ZF.Formula) : Program 3 :=
  exP (exP (conjP left (conjP right (fixedZF 3 graph))))

private def binary (a b : Nat) (graph : ZF.Formula) : Nat :=
  node 4 (node 4 (node 3 (pair a (node 3 (pair b graph.code)))))

private theorem eval_binaryP (left right : Program 3) (graph : ZF.Formula) (ρ : Fin 3 → Nat) :
    (binaryP left right graph).eval ρ = binary (left.eval ρ) (right.eval ρ) graph := by
  simp only [binaryP, binary, exP, conjP, app₂, eval_constNat, eval_fixedZF,
    eval_nodeCode, eval_pairCode]

/-- Translate a constructor with the specified result slot. The five branches
correspond to variable, zero, successor, addition and multiplication. -/
private def branch (z : Nat) (tag payload offset child left right : Program 3) : Program 3 :=
  let variableP := nodeCode.apply₂ (constNat 3 0)
    (pairCode.apply₂ (constNat 3 z) (add.apply₂ payload offset))
  let next := exP (conjP child (fixedZF 3 (G.succ z)))
  ifLt tag (constNat 3 1) variableP
    (ifLt tag (constNat 3 2) (fixedZF 3 (G.zero z))
      (ifLt tag (constNat 3 3) next
        (ifLt tag (constNat 3 4) (binaryP left right (G.add z))
          (binaryP left right (G.mul z)))))

private def output (z tag p offset child a b : Nat) : Nat :=
  if tag < 1 then node 0 (pair z (p + offset))
  else if tag < 2 then (G.zero z).code
  else if tag < 3 then node 4 (node 3 (pair child (G.succ z).code))
  else if tag < 4 then binary a b (G.add z)
  else binary a b (G.mul z)

private theorem eval_branch (z : Nat) (tag payload offset child left right : Program 3)
    (ρ : Fin 3 → Nat) :
    (branch G z tag payload offset child left right).eval ρ =
      output G z (tag.eval ρ) (payload.eval ρ) (offset.eval ρ) (child.eval ρ)
        (left.eval ρ) (right.eval ρ) := by
  simp only [branch, output, eval_ifLt, eval_constNat, eval_binaryP, eval_fixedZF, exP, conjP,
    app₂, eval_nodeCode, eval_pairCode, eval_add]

/-- A step reads the term code and allowance from the index. The third input
is the original allowance, shared by all entries. -/
def step : Program 3 :=
  let i : Program 3 := .proj 0
  let t := pred.apply₁ (leftCode.apply₁ i)
  let r := rightCode.apply₁ i
  let tag := leftCode.apply₁ t
  let p := rightCode.apply₁ t
  let offset := add.apply₂ (constNat 3 2) (sub.apply₂ (.proj 2) r)
  let get := fun x y ↦ readTable.apply₃ i (.proj 1) (pairCode.apply₂ x y)
  let child := leftCode.apply₁ (get p (pred.apply₁ r))
  let twoLess := sub.apply₂ r (constNat 3 2)
  let left := rightCode.apply₁ (get (leftCode.apply₁ p) twoLess)
  let right := leftCode.apply₁ (get (rightCode.apply₁ p) twoLess)
  let result := fun z ↦ branch G z tag p offset child left right
  pairCode.apply₂ (result 0) (result 1)

def entry (t r B : Nat) : Nat :=
  (paramCourse (step G)).eval (two (pair t r) B)

private theorem pred_node (tag p : Nat) : node tag p - 1 = pair tag p := rfl

private theorem entry_node (tag p r B : Nat) :
    entry G (node tag p) r B =
      let child := (unpair (entry G p (r - 1) B)).1
      let left := (unpair (entry G (unpair p).1 (r - 2) B)).2
      let right := (unpair (entry G (unpair p).2 (r - 2) B)).1
      let result := fun z ↦ output G z tag p (2 + (B - r)) child left right
      pair (result 0) (result 1) := by
  have ht := Coding.right_lt_node tag p
  have ha := Nat.lt_of_le_of_lt (Coding.unpair_fst_le p) ht
  have hb := Nat.lt_of_le_of_lt (Coding.unpair_snd_le p) ht
  have get (x y : Nat) (lt : x < node tag p) (le : y ≤ r) :
      readTable.eval (three (pair (node tag p) r)
        ((paramTable (step G)).eval (two (pair (node tag p) r) B)) (pair x y)) = entry G x y B :=
    eval_readTable_param (step G) B (Coding.pair_lt lt le)
  conv =>
    lhs
    unfold entry
    rw [eval_paramCourse]
    arg 1
    unfold step
  simp only [app₁, app₂, app₃, eval_branch, project, first₃, second₃, last₃, eval_leftCode,
    eval_rightCode, Coding.unpair_pair, eval_pred, pred_node, eval_sub, eval_add, eval_constNat,
    eval_pairCode, get p (r - 1) ht (Nat.sub_le _ _), get _ (r - 2) ha (Nat.sub_le _ _),
    get _ (r - 2) hb (Nat.sub_le _ _)]

private def value (d z : Nat) : Signed.Term → ZF.Formula
  | .var i => .eq z (i + d)
  | .zero => G.zero z
  | .succ a => .ex (.conj (value (d + 1) 0 a) (G.succ z))
  | .add a b => .ex (.ex (.conj (value (d + 2) 1 a)
      (.conj (value (d + 2) 0 b) (G.add z))))
  | .mul a b => .ex (.ex (.conj (value (d + 2) 1 a)
      (.conj (value (d + 2) 0 b) (G.mul z))))

/-- The doubled allowance accounts for a binary operation introducing two
binders even when only strict decrease of the term code is known. -/
private theorem entry_correct (t : Signed.Term) (r B : Nat)
    (fits : 2 * t.code ≤ r) (bound : r ≤ B) :
    entry G t.code r B = pair (value G (2 + (B - r)) 0 t).code
      (value G (2 + (B - r)) 1 t).code := by
  induction t generalizing r with
  | var i | zero =>
    rw [Signed.Term.code, entry_node]
    rfl
  | succ a ih =>
    have lt := Coding.right_lt_node 2 a.code
    rw [Signed.Term.code] at fits ⊢
    have child := ih (r - 1) (by omega) (by omega)
    rw [show 2 + (B - (r - 1)) = 2 + (B - r) + 1 by omega] at child
    rw [entry_node]
    simp only [child, Coding.unpair_pair]
    rfl
  | add a b ihA ihB | mul a b ihA ihB =>
    rw [Signed.Term.code] at fits
    have payload : 2 * pair a.code b.code + 2 ≤ r := by
      first
      | have lt := Coding.right_lt_node 3 (pair a.code b.code); omega
      | have lt := Coding.right_lt_node 4 (pair a.code b.code); omega
    have la := Coding.left_le_pair a.code b.code
    have lb := Coding.right_le_pair a.code b.code
    have left := ihA (r - 2) (by omega) (by omega)
    have right := ihB (r - 2) (by omega) (by omega)
    have shift : 2 + (B - (r - 2)) = 2 + (B - r) + 2 := by omega
    rw [shift] at left right
    rw [Signed.Term.code, entry_node]
    simp only [Coding.unpair_pair, left, right]
    rfl

def graphs : Graphs :=
  ⟨ZF.Omega.zero, fun z ↦ ZF.Omega.successor 0 (z + 1),
    fun z ↦ ZF.Omega.add 1 0 (z + 2), fun z ↦ ZF.Omega.mul 1 0 (z + 2)⟩

private theorem value_eq (t : Signed.Term) (d z : Nat) :
    value graphs d z t = ZF.Omega.value d z t := by
  induction t generalizing d z <;> simp only [value, ZF.Omega.value, *] <;> rfl

def compile : Program 1 :=
  let t : Program 1 := .proj 0
  let B := mul.apply₂ (constNat 1 2) t
  (paramCourse (step G)).apply₂ (pairCode.apply₂ t B) B

private theorem eval_compile (t : Signed.Term) :
    (compile G).eval (Fin.cases t.code Fin.elim0) =
      pair (value G 2 0 t).code (value G 2 1 t).code := by
  have h := entry_correct G t (2 * t.code) (2 * t.code) (Nat.le_refl _) (Nat.le_refl _)
  simp only [Nat.sub_self, Nat.add_zero] at h
  simp only [compile, app₂, project, Fin.cases_zero, eval_mul, eval_constNat, eval_pairCode]
  exact h

end ValueProgram

/-- Compile the two value predicates used by the arithmetic atom translator. -/
def valuePair : Program 1 := ValueProgram.compile ValueProgram.graphs

theorem eval_valuePair (t : Signed.Term) :
    valuePair.eval (Fin.cases t.code Fin.elim0) =
      pair (ZF.Omega.value 2 0 t).code (ZF.Omega.value 2 1 t).code := by
  exact (ValueProgram.eval_compile ValueProgram.graphs t).trans
    (congrArg (fun f : Nat → ZF.Formula ↦ pair (f 0).code (f 1).code)
      (funext (ValueProgram.value_eq t 2)))

end TimeTravelZF.Arithmetic.Program
