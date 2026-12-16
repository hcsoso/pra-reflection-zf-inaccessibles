import TimeTravelZF.MatrixTable

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Source.Matrix
open Arithmetic Arithmetic.Program Coding Stopping Lowering ZF ZF.Bisimulation Clause

section
variable (c : Cases) (x y m r i j : Nat) (ix : x + (m-r) = i) (jy : y + (m-r) = j)
include ix jy
theorem step_eqP (a b d e : Nat) :
    entry c x y m (Formula.eq a b).code (Formula.eq d e).code r =
      c.eqP.eval (two (problem i j (Formula.eq a b) (Formula.eq d e)) 0) := by
  simp only [problem, Formula.code, entry_node, ix, jy, result, unpair_pair]
  all_goals rfl

theorem step_memP (a b d e : Nat) :
    entry c x y m (Formula.mem a b).code (Formula.mem d e).code r =
      c.memP.eval (two (problem i j (Formula.mem a b) (Formula.mem d e)) 0) := by
  simp only [problem, Formula.code, entry_node, ix, jy, result, unpair_pair]
  all_goals rfl

theorem step_negP (A B : Formula) :
    entry c x y m A.neg.code B.neg.code r =
      c.negP.eval (two (problem i j A.neg B.neg) (entry c x y m B.code A.code r)) := by
  simp only [problem, Formula.code, entry_node, ix, jy, result]
  all_goals rfl

theorem step_conjP (A B C D : Formula) :
    entry c x y m (A.conj B).code (C.conj D).code r =
      c.conjP.eval (two (problem i j (A.conj B) (C.conj D)) (pair (entry c x y m A.code C.code r) (entry c x y m B.code D.code r))) := by
  simp only [problem, Formula.code, entry_node, ix, jy, result, unpair_pair]
  all_goals rfl

theorem step_exP (A B : Formula) :
    entry c x y m A.ex.code B.ex.code r =
      c.exP.eval (two (problem i j A.ex B.ex) (entry c x y m A.code B.code (r-1))) := by
  simp only [problem, Formula.code, entry_node, ix, jy, result]
  all_goals rfl
end

theorem entry_ok {n i j : Nat} {A B : Formula} (h : Match n i j A B)
    (x y m r : Nat) (ha : A.code ≤ r) (hb : B.code ≤ r) (le : r ≤ m)
    (ix : x + (m-r) = i) (jy : y + (m-r) = j) :
    Realizes (entry casesP x y m A.code B.code r) n (ctx3 i j A B) := by
  induction h generalizing r with
  | @atom n i j rel a b c d pa pb pc pd al ar =>
    have proof : Realizes ((atomicCase (atomProgram rel)).eval
        (two (problem i j (rel.atom a b) (rel.atom c d)) 0))
        n (ctx3 i j (rel.atom a b) (rel.atom c d)) := by
      rw [eval_atomicCase]
      exact eval_atomProgram rel pa pb pc pd al.related ar.related
        (List.mem_cons_of_mem _ (List.mem_cons_self ..))
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
    cases rel
    · simp only [Rel.atom] at proof ⊢
      rw [step_eqP _ _ _ _ _ _ _ ix jy]
      exact proof
    · simp only [Rel.atom] at proof ⊢
      rw [step_memP _ _ _ _ _ _ _ ix jy]
      exact proof
  | @neg n i j A B _ ih =>
    rw [Formula.code] at ha hb
    have la := Nat.le_trans (Nat.le_of_lt (right_lt_node 2 A.code)) ha
    have lb := Nat.le_trans (Nat.le_of_lt (right_lt_node 2 B.code)) hb
    have childProof := ih r lb la le ix jy
    rw [step_negP _ _ _ _ _ _ _ ix jy]
    exact negative_ok childProof
  | @conj n i j A B C D _ _ ih jh =>
    rw [Formula.code] at ha hb
    have la := Nat.le_trans (Nat.le_of_lt (right_lt_node 3 _)) ha
    have lb := Nat.le_trans (Nat.le_of_lt (right_lt_node 3 _)) hb
    have p := ih r (Nat.le_trans (left_le_pair ..) la) (Nat.le_trans (left_le_pair ..) lb) le ix jy
    have q := jh r (Nat.le_trans (right_le_pair ..) la) (Nat.le_trans (right_le_pair ..) lb) le ix jy
    rw [step_conjP _ _ _ _ _ _ _ ix jy]
    exact conjunction_ok p q
  | @ex n i j A B _ ih =>
    rw [Formula.code] at ha hb
    have la := Nat.lt_of_lt_of_le (right_lt_node 4 A.code) ha
    have lb := Nat.lt_of_lt_of_le (right_lt_node 4 B.code) hb
    have p := ih (r-1) (by omega) (by omega) (by omega) (by omega) (by omega)
    rw [step_exP _ _ _ _ _ _ _ ix jy]
    exact binder_ok p

def launch (courseP : Program 2) : Program 2 :=
  let ab : Program 2 := .proj 0
  courseP.apply₂ (pairCode.apply₂ ab ab) (pairCode.apply₂ (.proj 1) ab)

theorem launch_eq (courseP : Program 2) (ab xy : Nat) :
    (launch courseP).eval (two ab xy) = courseP.eval (two (pair ab ab) (pair xy ab)) := by
  simp only [launch, app₂, project, first₂, last₂, eval_pairCode]

def matrixP := launch (paramCourse (stepP casesP))

theorem eval_matrixP {n x y : Nat} {A B : Formula} (h : Match n x y A B) :
    Realizes (matrixP.eval (two (pair A.code B.code) (pair x y))) n (ctx3 x y A B) := by
  rw [matrixP, launch_eq]
  exact entry_ok h x y (pair A.code B.code) _ (left_le_pair ..) (right_le_pair ..)
    (Nat.le_refl _) (by simp) (by simp)

end TimeTravelZF.Aux.Replay.Numeric.Source.Matrix
