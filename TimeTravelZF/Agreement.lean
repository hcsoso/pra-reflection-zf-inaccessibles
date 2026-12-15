import TimeTravelZF.InterpretedMembership

/-! Agreement on interpreted members is preserved by interpreted equality.
Restrict agreement to a transitive envelope to obtain a set-sized code. -/
set_option autoImplicit false

namespace TimeTravelZF.Aux.Agreement
open F Der TimeTravelZF.Aux.Relation

def agree (i j : Nat) := all ((belongsAt 0 (i+1)).iff (belongsAt 0 (j+1)))

def matrix : ZF.Formula := ZF.Formula.all
  ((ZF.ObjectTranslation.atom ZF.Bisimulation.belongs 0 1).iff
   (ZF.ObjectTranslation.atom ZF.Bisimulation.belongs 0 2))

def restricted (h i j : Nat) :=
  conj (mem i (h+1)) (conj (mem j (h+1)) (agree i j))

def law (h : Nat) :=
  all (all ((entry (h+2) 0 1).iff (restricted (h+2) 0 1)))

variable {n m i j h u : Nat} {Γ : Ctx}

theorem matrixScoped : matrix.Scoped (n+2) := by
  simp only [matrix, ZF.Formula.scoped_all, ZF.Formula.scoped_iff]
  constructor <;> apply ZF.ObjectTranslation.scoped_atom ZF.Bisimulation.belongs_scoped <;> omega

theorem renameBelongs (σ : Nat → Nat) (a b : Nat) :
    (belongsAt a b).rename σ = belongsAt (σ a) (σ b) := by
  unfold belongsAt
  rw [embed_rename, ZF.ObjectTranslation.rename_atom ZF.Bisimulation.belongs_scoped]

theorem renameAgree (σ : Nat → Nat) (a b : Nat) :
    (agree a b).rename σ = agree (σ a) (σ b) := by
  simp only [agree, all, F.iff, imp, rename, renameBelongs]
  rfl

theorem codeZero : condition matrix 0 = law 0 := by
  have e : atPair matrix 0 1 3 = agree 0 1 := by
    unfold atPair
    rw [← embed_rename]
    exact renameAgree (args 0 1 3) 0 1
  unfold condition domain
  rw [e]
  rfl

theorem liftLaw (f : Nat) : (law f).lift = law (f+1) := by
  simp only [law, restricted, lift, all, F.iff, imp, rename, renameAgree]
  rfl

def specialize (hu : u < n) (p : agree i j ∈ Γ)
    (next : Der n m ((belongsAt u i).iff (belongsAt u j) :: Γ)) : Der n m Γ := by
  unfold agree at p
  apply useAll hu p
  simp only [inst, F.iff, imp, rename, renameBelongs, ZF.push_zero, ZF.push_succ, id_eq]
  exact next

def ofSame (hi : i < n) (hj : j < n) (eq : sameAt i j ∈ Γ)
    (bad : (agree i j).neg ∈ Γ) : Der n m Γ := by
  unfold agree at bad
  apply denyAll bad
  apply split (List.mem_cons_self ..)
  · apply denyImp (List.mem_cons_self ..)
    exact transportRight (i := 0) (j := i+1) (l := j+1) (by omega) (by omega) (by omega)
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (moreSame eq)))
      (List.mem_cons_self ..) (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  · apply denyImp (List.mem_cons_self ..)
    apply assertSame (a := j+1) (b := i+1) (by omega) (by omega)
    · exact sameSymm (a := i+1) (b := j+1) (by omega) (by omega)
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          (List.mem_cons_of_mem _ (moreSame eq)))) (List.mem_cons_self ..)
    exact transportRight (i := 0) (j := j+1) (l := i+1) (by omega) (by omega) (by omega)
      (List.mem_cons_self ..) (List.mem_cons_of_mem _ (List.mem_cons_self ..))
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))

def read (hi : i < n) (hj : j < n) (code : law h ∈ Γ)
    (next : Der n m ((entry h i j).iff (restricted h i j) :: Γ)) : Der n m Γ := by
  have first : (all ((entry (h+2) 0 1).iff (restricted (h+2) 0 1))).inst j =
      all ((entry (h+1) 0 (j+1)).iff (restricted (h+1) 0 (j+1))) := by
    simp only [inst, restricted, all, F.iff, imp, rename, renameAgree]
    rfl
  have second : ((entry (h+1) 0 (j+1)).iff (restricted (h+1) 0 (j+1))).inst i =
      (entry h i j).iff (restricted h i j) := by
    simp only [inst, restricted, F.iff, imp, rename, renameAgree]
    rfl
  unfold law at code
  apply useAll hj code
  rw [first]
  apply useAll hi (List.mem_cons_self ..)
  rw [second]
  refine keep ?_ next
  intro X hx
  rcases List.mem_cons.mp hx with rfl | old
  · exact List.mem_cons_self ..
  · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ old)

def put (hi : i < n) (hj : j < n) (code : law h ∈ Γ)
    (x : mem i (h+1) ∈ Γ) (y : mem j (h+1) ∈ Γ)
    (prove : Der n m ((agree i j).neg :: Γ))
    (bad : (entry h i j).neg ∈ Γ) : Der n m Γ := by
  apply read hi hj code
  apply unpack (List.mem_cons_self ..)
  apply split (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  · apply split (A := mem i (h+1)) (B := conj (mem j (h+1)) (agree i j)) (List.mem_cons_self ..)
    · exact clash (A := mem i (h+1)) (by simp [x]) (List.mem_cons_self ..)
    apply split (List.mem_cons_self ..)
    · exact clash (A := mem j (h+1)) (by simp [y]) (List.mem_cons_self ..)
    refine keep ?_ prove
    intro X hx
    rcases List.mem_cons.mp hx with rfl | old
    · exact List.mem_cons_self ..
    · simp [old]
  · exact clash (A := (entry h i j).neg) (by simp [bad]) (List.mem_cons_self ..)

end TimeTravelZF.Aux.Agreement
