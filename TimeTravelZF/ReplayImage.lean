import TimeTravelZF.ReplayAlignment

/-! Move parameters of a normalized instance through an inclusion. The
destination may have more identifications, so canonicalize again there. -/
set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay
open Game

def point (b : Board) := key b.dots.length b.graph.same

def Ref.send (f : Nat → Nat) : Ref → Ref
  | .point i => .point (f i)
  | .bound i => .bound i

def Body.send (f : Nat → Nat) : Body → Body
  | .eq i j => .eq (i.send f) (j.send f)
  | .prec i j => .prec (i.send f) (j.send f)
  | .mem i j => .mem (i.send f) (j.send f)
  | .bank i => .bank (i.send f)
  | .roof i => .roof (i.send f)
  | .row n i => .row n (i.send f)
  | .lt a b => .lt a b
  | .numEq a b => .numEq a b
  | .neg a => .neg (a.send f)
  | .conj a b => .conj (a.send f) (b.send f)
  | .ex a => .ex (a.send f)
  | .exN a => .exN (a.send f)

theorem Body.grade_send (A : Body) (f : Nat → Nat) : (A.send f).grade = A.grade := by
  induction A <;> simp only [send,grade, *]

theorem Ref.send_fill (f : Nat → Nat) (d i : Nat) (x : Ref) :
    (x.fill d i).send f = (x.send f).fill d (f i) := by
  cases x with
  | point => rfl
  | bound j => by_cases e : j = d <;> simp [fill,send,e]

theorem Body.send_obj (A : Body) (f : Nat → Nat) (d i : Nat) :
    (A.openObj d i).send f = (A.send f).openObj d (f i) := by
  induction A generalizing d <;> simp only [openObj,send,Ref.send_fill, *]

theorem Body.send_num (A : Body) (f : Nat → Nat) (d i : Nat) :
    (A.openNum d i).send f = (A.send f).openNum d i := by
  induction A generalizing d <;> simp only [openNum,send, *]

theorem Body.grade_obj (A : Body) (d i : Nat) : (A.openObj d i).grade = A.grade := by
  induction A generalizing d <;> simp only [openObj,grade, *]

theorem Body.grade_num (A : Body) (d i : Nat) : (A.openNum d i).grade = A.grade := by
  induction A generalizing d <;> simp only [openNum,grade, *]

theorem Ref.send_protect (f : Nat → Nat) (ρ : Nat → Ref) :
    Ref.send f ∘ protect ρ = protect (Ref.send f ∘ ρ) := by
  funext i
  cases i with
  | zero => rfl
  | succ i =>
    change ((ρ i).shift).send f = ((ρ i).send f).shift
    cases ρ i <;> rfl

theorem send_close (f : Nat → Nat) (A : F) (ρ : Nat → Ref) (ν : Nat → Expr) :
    (close ρ ν A).send f = close (Ref.send f ∘ ρ) ν A := by
  induction A generalizing ρ ν <;>
    simp only [close, Body.send, *, Ref.send_protect, Function.comp_apply]

variable {a b : Board} {f : Nat → Nat} {r i j : Nat}

theorem point_eq (sat : a.Saturated) (same : a.same i j = true) :
    point a i = point a j := by
  obtain ⟨_,_,e⟩ := sat
  rw [Board.same,e,List.contains_iff_mem] at same
  unfold point
  rw [e]
  exact (key_iff (GraphFacts.same_bounds same).1 (GraphFacts.same_bounds same).2).mpr same

theorem point_map (h : Graded a b f r) (sa : a.Saturated) (sb : b.Saturated)
    (hi : i < a.dots.length) : (point b ∘ f) (point a i) = point b (f i) := by
  have eq : a.same i (point a i) = true ∧ point a i < a.dots.length := by
    obtain ⟨g,e,hg⟩ := sa
    simp only [Board.same,point,hg,List.contains_iff_mem]
    have m := key_mem (g := g) (e := e) hi
    exact ⟨m,(GraphFacts.same_bounds m).2⟩
  exact (point_eq sb (h.same hi eq.2 eq.1)).symm

theorem send_onBoard (h : Graded a b f r) (sa : a.Saturated) (sb : b.Saturated)
    (A : F) (ρ : Nat → Nat) (ns : List Nat)
    (valid : ∀ i, i < A.obj → ρ i < a.dots.length) :
    (onBoard a ρ ns A).send (point b ∘ f) = onBoard b (f ∘ ρ) ns A := by
  unfold onBoard actual
  rw [send_close]
  apply close_congr
  intro i hi
  exact congrArg Ref.point (point_map h sa sb (valid i hi))

end TimeTravelZF.Aux.Replay
