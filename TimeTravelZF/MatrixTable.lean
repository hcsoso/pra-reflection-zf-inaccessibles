import TimeTravelZF.MatrixBinder

/-! The table is indexed by a pair of formula codes and the remaining
binder allowance. At negation the requested pair is reversed. The
square pairing keeps it strictly below the parent because the larger
of the two coordinates strictly decreases. -/
set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Source.Matrix
open Arithmetic Arithmetic.Program Coding Stopping Lowering ZF Clause

theorem reversed_lt {a b c d : Nat} (ha : a < c) (hb : b < d) :
    pair b a < pair c d := by
  let m := max a b
  have low : pair b a ≤ pair m m := pair_mono (Nat.le_max_right ..) (Nat.le_max_left ..)
  apply Nat.lt_of_le_of_lt low
  have gap : pair m m < (m+1)*(m+1) := by
    simp only [pair, Nat.lt_irrefl, ↓reduceIte, Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]
    omega
  by_cases h : a ≤ b
  · have bound : m+1 ≤ d := by unfold m; omega
    refine Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le gap (Nat.mul_le_mul bound bound)) ?_
    simp only [pair]
    split
    · omega
    · have sq := Nat.mul_le_mul (show d ≤ c by omega) (show d ≤ c by omega)
      omega
  · have bound : m+1 ≤ c := by unfold m; omega
    exact Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le gap (Nat.mul_le_mul bound bound))
      (by unfold pair; split
          · have sq := Nat.mul_le_mul (show c ≤ d by omega) (show c ≤ d by omega)
            omega
          · omega)

structure Cases where
  eqP : Program 2
  memP : Program 2
  negP : Program 2
  conjP : Program 2
  exP : Program 2

def casesP : Cases := ⟨atomicCase (atomProgram .eq), atomicCase (atomProgram .mem),
  negative, conjunction, binder⟩

def key (a b r : Nat) := pair (pair a b) r
def env (x y m : Nat) := pair (pair x y) m

def stepP (c : Cases) : Program 3 :=
  let index : Program 3 := .proj 0
  let arg : Program 3 := .proj 2
  let coords := leftCode.apply₁ arg
  let src := leftCode.apply₁ index
  let r := rightCode.apply₁ index
  let d := sub.apply₂ (rightCode.apply₁ arg) r
  let current := pairCode.apply₂ (add.apply₂ (leftCode.apply₁ coords) d)
    (add.apply₂ (rightCode.apply₁ coords) d)
  let state := pairCode.apply₂ current src
  let a := leftCode.apply₁ src
  let b := rightCode.apply₁ src
  let t := tagP a
  let l := bodyP a
  let u := bodyP b
  let get := fun x y z => readTable.apply₃ index (.proj 1)
    (pairCode.apply₂ (pairCode.apply₂ x y) z)
  let emit := fun f v => Program.apply₂ f state v
  let test := fun j => ifLt t (constNat 3 j)
  let children := pairCode.apply₂ (get (leftCode.apply₁ l) (leftCode.apply₁ u) r)
    (get (rightCode.apply₁ l) (rightCode.apply₁ u) r)
  test 1 (emit c.eqP (constNat 3 0))
    (test 2 (emit c.memP (constNat 3 0))
      (test 3 (emit c.negP (get u l r))
        (test 4 (emit c.conjP children) (emit c.exP (get l u (pred.apply₁ r))))))

def result (c : Cases) (t state l u r : Nat) (get : Nat → Nat → Nat → Nat) :=
  if t < 1 then c.eqP.eval (two state 0)
  else if t < 2 then c.memP.eval (two state 0)
  else if t < 3 then c.negP.eval (two state (get u l r))
  else if t < 4 then c.conjP.eval (two state
    (pair (get (unpair l).1 (unpair u).1 r) (get (unpair l).2 (unpair u).2 r)))
  else c.exP.eval (two state (get l u (r-1)))

theorem step_eq (c : Cases) (t l w u r x y m tab : Nat) :
    let i := key (node t l) (node w u) r
    let state := pair (pair (x+(m-r)) (y+(m-r))) (pair (node t l) (node w u))
    (stepP c).eval (three i tab (env x y m)) =
      result c t state l u r (fun a b j => readTable.eval (three i tab (key a b j))) := by
  simp only [stepP, key, env, result, eval_ifLt, app₁, app₂, app₃, project, first₃, second₃,
    last₃, eval_leftCode, eval_rightCode, unpair_pair, eval_constNat, eval_pairCode, eval_add,
    eval_sub, eval_pred, eval_tagP, eval_bodyP, tag_node, body_node]

def entry (c : Cases) (x y m a b r : Nat) :=
  (paramCourse (stepP c)).eval (two (key a b r) (env x y m))

theorem entry_node (c : Cases) (t l w u r x y m : Nat) :
    entry c x y m (node t l) (node w u) r =
      result c t (pair (pair (x+(m-r)) (y+(m-r))) (pair (node t l) (node w u))) l u r
        (entry c x y m) := by
  have a := right_lt_node t l
  have b := right_lt_node w u
  have small := pair_lt a (Nat.le_of_lt b)
  have fst := pair_lt (Nat.lt_of_le_of_lt (unpair_fst_le l) a)
    (Nat.le_trans (unpair_fst_le u) (Nat.le_of_lt b))
  have snd := pair_lt (Nat.lt_of_le_of_lt (unpair_snd_le l) a)
    (Nat.le_trans (unpair_snd_le u) (Nat.le_of_lt b))
  have get {p q j : Nat} (h : pair p q < pair (node t l) (node w u)) (le : j ≤ r) :=
    eval_readTable_param (stepP c) (env x y m) (pair_lt h le)
  unfold entry
  rw [eval_paramCourse, step_eq]
  simp only [result, key]
  rw [get (reversed_lt a b) (Nat.le_refl _), get fst (Nat.le_refl _), get snd (Nat.le_refl _),
    get small (Nat.sub_le _ _)]

end TimeTravelZF.Aux.Replay.Numeric.Source.Matrix
