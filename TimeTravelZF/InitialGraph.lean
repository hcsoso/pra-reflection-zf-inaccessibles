import TimeTravelZF.TracePairs

/-! A one-pair graph has exactly the prescribed value at the empty
index. Its witnesses can be arbitrary representatives. -/
set_option autoImplicit false

namespace TimeTravelZF.Aux.Trace
open F Der Rows
open TimeTravelZF.Aux.Union (tail)

variable {n m g y z p i v : Nat} {Γ : Ctx}

structure Initial (n : Nat) (Γ : Ctx) (g p y z : Nat) : Prop where
  hg : g < n
  hp : p < n
  hy : y < n
  hz : z < n
  zero : vacant y ∈ Γ
  pair : Relation.ordered.test y z p ∈ Γ
  single : Relation.pair.test p p g ∈ Γ

namespace Initial

variable (h : Initial n Γ g p y z)
include h

theorem cons (A : F) : Initial n (A :: Γ) g p y z :=
  ⟨h.hg,h.hp,h.hy,h.hz,List.mem_cons_of_mem _ h.zero,
    List.mem_cons_of_mem _ h.pair,List.mem_cons_of_mem _ h.single⟩

theorem up {A B : F} : Initial (n+1) (A :: B :: Γ.map lift) (g+1) (p+1) (y+1) (z+1) :=
  ⟨Nat.succ_lt_succ h.hg, Nat.succ_lt_succ h.hp, Nat.succ_lt_succ h.hy, Nat.succ_lt_succ h.hz,
    by rw [← liftVacant]; exact upTwo h.zero,
    by rw [← Relation.liftTest]; exact upTwo h.pair,
    by rw [← Relation.liftTest]; exact upTwo h.single⟩

def first (bad : (entry g y z).neg ∈ Γ) : Der n m Γ := by
  apply assertBelongs h.hp h.hg
  · exact putPair h.hp (List.mem_cons_of_mem _ h.single) (Or.inl rfl) (List.mem_cons_self ..)
  exact giveEntry h.hp (List.mem_cons_self ..) (List.mem_cons_of_mem _ h.pair)
    (List.mem_cons_of_mem _ bad)

def coverage (bad : (covered g y).neg ∈ Γ) : Der n m Γ := by
  apply challenge (A := belongsAt 0 (g+1)) (B := presented 0 (y+1)) bad
  apply splitPair (u := 0) (by omega) h.up.single (List.mem_cons_self ..)
  all_goals
    exact terminalPresentation (x := 0) (by omega) (Nat.succ_lt_succ h.hy)
      (Nat.succ_lt_succ h.hz) (Nat.succ_lt_succ h.hp) (List.mem_cons_self ..)
      (h.up.cons _).pair (tail (List.mem_cons_self ..))

def value (hi : i < n) (hv : v < n) (pos : entry g i v ∈ Γ)
    (bad : (sameAt v z).neg ∈ Γ) : Der n m Γ := by
  apply openEntry pos
  apply splitPair (u := 0) (by omega) h.up.single (List.mem_cons_self ..)
  all_goals
    refine cut (Relation.ordered.fits (Nat.succ_lt_succ hi) (Nat.succ_lt_succ hv)
      (Nat.succ_lt_succ h.hp)) ?_ ?_
    · apply identify (Nat.succ_lt_succ hi) (Nat.succ_lt_succ hv)
        (Nat.succ_lt_succ h.hy) (Nat.succ_lt_succ h.hz) (Nat.succ_lt_succ h.hp)
        (List.mem_cons_self ..) ((h.up.cons _).cons _).pair
      exact clash (List.mem_cons_self ..) (tail (tail (moreNotSame bad)))
    · exact Relation.ordered.move (Nat.succ_lt_succ hi) (Nat.succ_lt_succ hv) (Nat.succ_pos _)
        (Nat.succ_lt_succ hi) (Nat.succ_lt_succ hv) (Nat.succ_lt_succ h.hp)
        (List.mem_cons_of_mem _ (List.mem_cons_self ..)) (Or.inl rfl) (Or.inl rfl)
        (Or.inr (Or.inl ⟨rfl,rfl⟩)) (List.mem_cons_of_mem _ (tail (List.mem_cons_self ..)))
        (List.mem_cons_self ..)

def total (hi : i < n) (eq : sameAt i y ∈ Γ) (bad : (totalAt g i).neg ∈ Γ) :
    Der n m Γ := by
  apply denyTotal h.hz bad
  · refine cut (Relation.entry.fits h.hg h.hy h.hz) ?_
      (((h.cons _).cons _).first (List.mem_cons_self ..))
    exact Relation.entry.move h.hg h.hy h.hz h.hg hi h.hz (tail eq)
      (Or.inl rfl) (Or.inr (Or.inr ⟨rfl,rfl⟩)) (Or.inl rfl) (List.mem_cons_self ..)
      (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  · apply challenge (A := entry (g+1) (i+1) 0) (B := sameAt 0 (z+1)) (List.mem_cons_self ..)
    exact (h.cons _).up.value (Nat.succ_lt_succ hi) (Nat.succ_pos _) (List.mem_cons_self ..)
      (List.mem_cons_of_mem _ (List.mem_cons_self ..))

def functionality (bad : (functional g y).neg ∈ Γ) : Der n m Γ := by
  unfold functional at bad
  apply challenge bad
  apply casesOr (A := belongsAt 0 (y+1)) (B := sameAt 0 (y+1)) (List.mem_cons_self ..)
  · exact exclude (u := 0) (by omega) (h.up.cons _).zero (List.mem_cons_self ..)
  · exact (h.up.cons _).total (i := 0) (by omega) (List.mem_cons_self ..)
      (tail (List.mem_cons_self ..))

def valid (bad : (graph g y).neg ∈ Γ) : Der n m Γ := by
  unfold graph at bad
  apply split bad
  · exact (h.cons _).coverage (List.mem_cons_self ..)
  · exact (h.cons _).functionality (List.mem_cons_self ..)

end Initial

def withInitial (hy : y < n) (hz : z < n) (zero : vacant y ∈ Γ)
    (next : ∀ {Δ : Ctx}, Initial (n+2) Δ 0 1 (y+2) (z+2) →
      (∀ A ∈ Γ, A.lift.lift ∈ Δ) → Der (n+2) m Δ) : Der n m Γ := by
  apply withOrdered hy hz
  apply withPair (x := 0) (y := 0) (by omega) (by omega)
  simp only [List.map_cons, Relation.liftTest]
  apply next
  · exact ⟨by omega, by omega, by omega, by omega,
      by rw [← liftVacant, ← liftVacant]; exact upTwo (upMem zero),
      List.mem_cons_of_mem _ (List.mem_cons_self ..), List.mem_cons_self ..⟩
  · exact fun _ h => upTwo (upMem h)

end TimeTravelZF.Aux.Trace
