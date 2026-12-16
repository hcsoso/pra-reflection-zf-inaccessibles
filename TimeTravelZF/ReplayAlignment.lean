import TimeTravelZF.SavedPair
import TimeTravelZF.ReplayMatch

/-! Comparison after a trip uses the graph of the output board, which can
identify additional points. Coordinate lists need not be injective. -/
set_option autoImplicit false

namespace TimeTravelZF.Aux.Replay
open Game

theorem close_congr (A : F) (ρ σ : Nat → Ref) (ν : Nat → Expr)
    (h : ∀ i, i < A.obj → ρ i = σ i) : close ρ ν A = close σ ν A := by
  induction A generalizing ρ σ ν with
  | eq i j | mem i j | prec i j =>
    simp only [F.obj] at h
    simp only [close,h i (by omega),h j (by omega)]
  | roof i | bank i | row _ i =>
    simp only [F.obj] at h
    simp only [close,h i (by omega)]
  | numEq | lt => rfl
  | neg A ih | exN A ih => simp only [close]; congr 1; exact ih _ _ _ h
  | conj A B l r =>
    simp only [F.obj] at h
    rw [close,close,l ρ σ ν (fun i hi => h i (by omega)),
      r ρ σ ν (fun i hi => h i (by omega))]
  | ex A ih =>
    simp only [F.obj] at h
    rw [close,close]
    congr 1
    apply ih
    intro i hi
    cases i with
    | zero => rfl
    | succ i => exact congrArg Ref.shift (h i (by omega))

def onBoard (b : Board) (ρ : Nat → Nat) (ns : List Nat) :=
  actual (key b.dots.length b.graph.same ∘ ρ) ns

theorem onBoard_congr {b : Board} (sat : b.Saturated) (A : F)
    (ρ σ : Nat → Nat) (ns : List Nat) (h : ∀ i, i < A.obj → b.same (ρ i) (σ i) = true) :
    onBoard b ρ ns A = onBoard b σ ns A := by
  apply close_congr
  intro i hi
  apply congrArg Ref.point
  obtain ⟨glue,arrows,e⟩ := sat
  have eq := h i hi
  rw [Board.same,e,List.contains_iff_mem] at eq
  simp only [Function.comp_apply,e]
  exact (key_iff (GraphFacts.same_bounds eq).1 (GraphFacts.same_bounds eq).2).mpr eq

variable {N a j v target x z r : Nat} {b : Batch N} {s : State} {f : Nat → Nat}
    {moves : List Move}

/-- The caller supplies only early object parameters in the argument.
After restoration the frozen formula and the carried formula coincide. -/
theorem returnInstance (p : b.Saved s f) (ok : run N (seed N) moves = some s)
    (paid : r + 1 ≤ p.travel.key.credit) (A : F) (ρ σ : Nat → Nat) (ns : List Nat)
    (early : ∀ i, i < A.obj → ρ i < b.first)
    (matchAt : ∀ i, i < A.obj → s.now.same (f (ρ i)) (σ i) = true) :
    onBoard p.travel.out.now ρ ns A =
      onBoard p.travel.out.now (p.travel.shift ∘ σ) ns A := by
  obtain ⟨play,_,_,_,_,agree⟩ := Batch.enter p ok paid
  exact onBoard_congr (saturated_run play) _ _ _ _ fun i hi =>
    agree (early i hi) (matchAt i hi)

/-- Slot zero is the member. The other object slots are read from the
insert's history at its fixed birth coordinates. The sealed evidence
and the incoming denial therefore refer to exactly the same instance. -/
theorem sealedInstance {pay upper : Dot} (p : b.Seal s f a j v target)
    (ok : run N (seed N) moves = some s)
    (hk : s.now.dots[x]? = some pay) (hz : s.now.dots[z]? = some upper)
    (pair : companion x pay upper = true) (hit : s.now.same target x = true)
    (paid : r+2 ≤ pay.credit) (A : F) (coords ρ σ : Nat → Nat) (ns : List Nat)
    (frozen : ∀ i, i+1 < A.obj → p.pivot.hist[coords i]? = some (ρ i))
    (live : ∀ i, i+1 < A.obj → ∃ w, pay.hist[coords i]? = some w ∧
      s.now.same w (σ i) = true) :
    ∃ d : Travel s N x z (f b.first) (f (b.first+1)) j,
      run N (seed N) (moves ++ [.trip x z (f b.first) (f (b.first+1)) j]) = some d.out ∧
      (∀ m, Passage b.frozen d.out id m) ∧ Passage s d.out d.shift (r+1) ∧
      onBoard d.out.now (ZF.push a ρ) ns A =
        onBoard d.out.now (d.shift ∘ ZF.push v σ) ns A := by
  obtain ⟨d,_,_,play,_,member,past,future,align⟩ := Batch.openSealed p ok hk hz pair hit paid
  refine ⟨d,play,past,future,onBoard_congr (saturated_run play) _ _ _ _ ?_⟩
  intro i hi
  cases i with
  | zero => exact member
  | succ i =>
    obtain ⟨w,hw,eq⟩ := live i hi
    obtain ⟨c,hc,matchC⟩ := align hw eq
    cases Option.some.inj (hc.symm.trans (frozen i hi))
    exact matchC

end TimeTravelZF.Aux.Replay
