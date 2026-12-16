import TimeTravelZF.ReplayBody
import TimeTravelZF.GraphFacts

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay
open ZF Dots Dots.Graph GraphFacts

def sourceGrade : F → Nat
  | .neg a => sourceGrade a + 1
  | .conj a b => max (sourceGrade a) (sourceGrade b)
  | .ex a | .exN a => sourceGrade a
  | _ => 0

def Body.grade : Body → Nat
  | .neg a => grade a + 1
  | .conj a b => max (grade a) (grade b)
  | .ex a | .exN a => grade a
  | _ => 0

theorem grade_close (A : F) (ρ : Nat → Ref) (ν : Nat → Expr) :
    (close ρ ν A).grade = sourceGrade A := by
  induction A generalizing ρ ν <;> simp only [close, Body.grade, sourceGrade, *]

theorem grade_match {A C : F} {ρ τ : Nat → Nat} {ns ms : List Nat}
    (h : actual ρ ns A = actual τ ms C) : sourceGrade A = sourceGrade C := by
  simpa only [actual, grade_close] using congrArg Body.grade h

/-- Comparisons may use different assignments and different source syntax. -/
theorem match_num {A C : F} {ρ τ : Nat → Nat} {ns ms : List Nat}
    (h : actual ρ ns A.exN = actual τ ms C.exN) (n : Nat) :
    actual ρ (n :: ns) A = actual τ (n :: ms) C :=
  (actual_exN ρ ns A h n).symm.trans (actual_exN τ ms C rfl n)

theorem match_obj {A C : F} {ρ τ : Nat → Nat} {ns ms : List Nat}
    (h : actual ρ ns A.ex = actual τ ms C.ex) (v : Nat) :
    actual (push v ρ) ns A = actual (push v τ) ms C :=
  (actual_ex ρ ns A h v).symm.trans (actual_ex τ ms C rfl v)

/-- Use the first representative in a finite class. Out-of-range slots
must be rejected by the caller before using key_iff. -/
def rowOf (n : Nat) (s : Edges) (i : Nat) :=
  (List.range n).filter (fun j => decide ((i,j) ∈ s))

def key (n : Nat) (s : Edges) (i : Nat) := (rowOf n s i).headD i

variable {n i j : Nat} {g e : Edges}

private theorem key_mem (hi : i < n) :
    (i, key n (saturate n g e).same i) ∈ (saturate n g e).same := by
  let s := (saturate n g e).same
  have hm : key n s i ∈ rowOf n s i := by
    have self : i ∈ rowOf n s i :=
      List.mem_filter.mpr ⟨List.mem_range.mpr hi, decide_eq_true (same_refl hi)⟩
    unfold key
    cases hr : rowOf n s i with
    | nil => simp [hr] at self
    | cons => simp
  exact of_decide_eq_true (List.mem_filter.mp hm).2

theorem key_iff (hi : i < n) (hj : j < n) :
    key n (saturate n g e).same i = key n (saturate n g e).same j ↔
      (i,j) ∈ (saturate n g e).same := by
  constructor
  · intro h
    have a := key_mem (g := g) (e := e) hi
    rw [h] at a
    exact same_trans a (same_symm (key_mem hj))
  · intro h
    let s := (saturate n g e).same
    have rows : rowOf n s i = rowOf n s j := by
      unfold rowOf
      have eq : (fun k => decide ((i,k) ∈ s)) = (fun k => decide ((j,k) ∈ s)) := by
        funext k
        have eqv : (i,k) ∈ s ↔ (j,k) ∈ s :=
          ⟨same_trans (same_symm h), same_trans h⟩
        simp only [eqv]
      rw [eq]
    have self : j ∈ rowOf n s j :=
      List.mem_filter.mpr ⟨List.mem_range.mpr hj, decide_eq_true (same_refl hj)⟩
    change (rowOf n s i).headD i = (rowOf n s j).headD j
    rw [rows]
    cases hr : rowOf n s j with
    | nil => simp [hr] at self
    | cons => rfl

theorem match_same {A C : F} {ρ τ : Nat → Nat} {ns ms : List Nat}
    (h : actual ρ ns A.ex = actual τ ms C.ex)
    (he : (i,j) ∈ (saturate n g e).same) :
    actual (push (key n (saturate n g e).same i) ρ) ns A =
    actual (push (key n (saturate n g e).same j) τ) ms C := by
  rw [(key_iff (same_bounds he).1 (same_bounds he).2).mpr he]
  exact match_obj h _

example (ρ : Nat → Nat) :
    actual ρ [3] (.exN (.numEq (.add (.var 0) (.mul (.var 1) (.var 1))) (.var 1))) =
    actual ρ [9,3] (.exN (.numEq (.add (.var 0) (.var 1)) (.var 2))) := by rfl

end TimeTravelZF.Aux.Replay
