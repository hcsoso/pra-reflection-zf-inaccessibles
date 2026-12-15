import TimeTravelZF.InitialGraph

/-! The same trace rules serve addition and multiplication. The base
value for addition is the first argument. For multiplication it is zero.
The multiplication step adds the first argument to the preceding value. -/
set_option autoImplicit false

namespace TimeTravelZF.Aux.Trace
open F Der Rows
open TimeTravelZF.Aux.Union (tail)

inductive Op where
  | plus
  | times

namespace Op

def rel : Op → Relation
  | plus => .add
  | times => .mul

def start : Op → Nat → Nat → F
  | plus, x, v => sameAt v x
  | times, _, v => vacant v

def step : Op → Nat → Nat → Nat → F
  | plus, _, v, u => successor u v
  | times, x, v, u => Relation.add.test v x u

def base (o : Op) (f x : Nat) :=
  ex (ex (conj (vacant 1) (conj (entry (f+2) 1 0) (o.start (x+2) 0))))

def advance (o : Op) (f x i v : Nat) :=
  ex (ex (conj (successor 1 (i+2)) (conj (entry (f+2) 1 0) (o.step (x+2) (v+2) 0))))

def steps (o : Op) (f x y : Nat) :=
  all (all ((belongsAt 1 (y+2)).imp ((entry (f+2) 1 0).imp (o.advance (f+2) (x+2) 1 0))))

def body (o : Op) (f x y z : Nat) :=
  conj (graph f y) (conj (o.base f x) (conj (entry f y z) (o.steps f x y)))

theorem expansion (o : Op) (x y z : Nat) :
    o.rel.test x y z = ex (o.body 0 (x+1) (y+1) (z+1)) := by cases o <;> rfl

theorem renVacant (σ : Nat → Nat) (y : Nat) : (vacant y).rename σ = vacant (σ y) := by
  simp only [vacant, all, rename, Agreement.renameBelongs]
  rfl

theorem renSucc (σ : Nat → Nat) (y x : Nat) :
    (successor y x).rename σ = successor (σ y) (σ x) := by
  simp only [successor, all, F.iff, imp, rename, Agreement.renameBelongs, renameIndex]
  rfl

theorem renGraph (σ : Nat → Nat) (f y : Nat) :
    (graph f y).rename σ = graph (σ f) (σ y) := by
  simp only [graph, covered, functional, all, imp, rename, Agreement.renameBelongs,
    renameIndex, Relation.renameTest, renameTotal]
  rfl

theorem renStart (o : Op) (σ : Nat → Nat) (x v : Nat) :
    (o.start x v).rename σ = o.start (σ x) (σ v) := by
  cases o
  · exact renameSameAt ..
  · exact renVacant ..

theorem renStep (o : Op) (σ : Nat → Nat) (x v u : Nat) :
    (o.step x v u).rename σ = o.step (σ x) (σ v) (σ u) := by
  cases o
  · exact renSucc ..
  · exact Relation.add.renameTest ..

theorem renBase (o : Op) (σ : Nat → Nat) (f x : Nat) :
    (o.base f x).rename σ = o.base (σ f) (σ x) := by
  simp only [base, entry, rename, renVacant, Relation.renameTest, renStart]
  rfl

theorem renAdvance (o : Op) (σ : Nat → Nat) (f x i v : Nat) :
    (o.advance f x i v).rename σ = o.advance (σ f) (σ x) (σ i) (σ v) := by
  simp only [advance, entry, rename, renSucc, Relation.renameTest, renStep]
  rfl

theorem renSteps (o : Op) (σ : Nat → Nat) (f x y : Nat) :
    (o.steps f x y).rename σ = o.steps (σ f) (σ x) (σ y) := by
  simp only [steps, all, imp, entry, rename, Agreement.renameBelongs, Relation.renameTest, renAdvance]
  rfl

theorem renBody (o : Op) (σ : Nat → Nat) (f x y z : Nat) :
    (o.body f x y z).rename σ = o.body (σ f) (σ x) (σ y) (σ z) := by
  simp only [body, entry, rename, renGraph, renBase, Relation.renameTest, renSteps]

variable {n m x y z f i v : Nat} {Γ : Ctx} {o : Op}

def giveTrace (hf : f < n) (bad : (o.rel.test x y z).neg ∈ Γ)
    (valid : Der n m ((graph f y).neg :: Γ))
    (first : Der n m ((o.base f x).neg :: Γ))
    (last : Der n m ((entry f y z).neg :: Γ))
    (run : Der n m ((o.steps f x y).neg :: Γ)) : Der n m Γ := by
  rw [expansion] at bad
  apply instanceAt hf bad
  simp only [inst, renBody, ZF.push_zero, ZF.push_succ, id_eq]
  unfold body
  apply split (List.mem_cons_self ..)
  · refine keep ?_ valid
    intro X h
    exact List.mem_cons.mpr ((List.mem_cons.mp h).imp_right (fun q => List.mem_cons_of_mem _ q))
  apply split (List.mem_cons_self ..)
  · refine keep ?_ first
    intro X h
    exact List.mem_cons.mpr ((List.mem_cons.mp h).imp_right (fun q => tail q))
  apply split (List.mem_cons_self ..)
  · refine keep ?_ last
    intro X h
    exact List.mem_cons.mpr ((List.mem_cons.mp h).imp_right (fun q => List.mem_cons_of_mem _ (tail q)))
  · refine keep ?_ run
    intro X h
    exact List.mem_cons.mpr ((List.mem_cons.mp h).imp_right (fun q => List.mem_cons_of_mem _ (tail q)))

def giveBase (hi : i < n) (hv : v < n) (zero : vacant i ∈ Γ) (startAt : o.start x v ∈ Γ)
    (bad : (o.base f x).neg ∈ Γ) (first : Der n m ((entry f i v).neg :: Γ)) : Der n m Γ := by
  unfold base at bad
  apply instanceAt hi bad
  simp only [inst, entry, rename, renVacant, Relation.renameTest, renStart, ZF.push_zero,
    ZF.push_succ, ZF.up_succ, ZF.up_zero, id_eq]
  apply instanceAt hv (List.mem_cons_self ..)
  simp only [inst, rename, renVacant, Relation.renameTest, renStart,
    ZF.push_zero, ZF.push_succ, id_eq]
  apply split (List.mem_cons_self ..)
  · exact clash (A := vacant i) (by simp [zero]) (List.mem_cons_self ..)
  apply split (List.mem_cons_self ..)
  · refine keep ?_ first
    intro X h
    exact List.mem_cons.mpr ((List.mem_cons.mp h).imp_right (fun q => List.mem_cons_of_mem _ (tail q)))
  exact clash (A := o.start x v) (by simp [startAt]) (List.mem_cons_self ..)

def noSteps (zero : vacant y ∈ Γ) (bad : (o.steps f x y).neg ∈ Γ) : Der n m Γ := by
  unfold steps at bad
  apply denyAll bad
  apply challenge (List.mem_cons_self ..)
  have h := upMem (upMem zero)
  rw [liftVacant, liftVacant] at h
  exact exclude (u := 1) (x := y+2) (by omega) (tail (List.mem_cons_of_mem _ h))
    (List.mem_cons_self ..)

def initial (hy : y < n) (hz : z < n) (zero : vacant y ∈ Γ) (a : o.start x z ∈ Γ)
    (bad : (o.rel.test x y z).neg ∈ Γ) : Der n m Γ := by
  apply withInitial hy hz zero
  intro Δ h prior
  have old := prior _ a
  have deny := prior _ bad
  simp only [lift, renStart] at old
  simp only [lift, rename, Relation.renameTest] at deny
  apply giveTrace (o := o) h.hg deny
  · exact (h.cons _).valid (List.mem_cons_self ..)
  · apply giveBase h.hy h.hz (h.cons _).zero (List.mem_cons_of_mem _ old) (List.mem_cons_self ..)
    exact ((h.cons _).cons _).first (List.mem_cons_self ..)
  · exact (h.cons _).first (List.mem_cons_self ..)
  · exact noSteps (h.cons _).zero (List.mem_cons_self ..)

end Op
end TimeTravelZF.Aux.Trace
