import TimeTravelZF.Selection

/-! Separation uses the same translated test for both the raw and
interpreted sets. Only its first argument changes representative. -/
set_option autoImplicit false

namespace TimeTravelZF.Aux.Selection
open F Der ZF.Bisimulation
open TimeTravelZF.Aux.Union (tail)

variable {n k : Nat} {A : ZF.Formula} {Γ : Ctx}

private theorem upLaw {B C : F} (h : law A 1 2 3 ∈ Γ) :
    law A 2 3 4 ∈ B :: C :: Γ.map lift := by
  rw [← liftLaw]
  exact upTwo h

private def unpackRaw (h : law A 2 3 4 ∈ Γ) (raw : mem 0 2 ∈ Γ)
    (next : Der (n+1) 0 (mem 0 3 :: atArg A 0 4 :: Γ)) : Der (n+1) 0 Γ := by
  apply read (i := 0) (Nat.succ_pos _) h
  apply useIff (List.mem_cons_self ..) (List.mem_cons_of_mem _ raw)
  apply unpack (List.mem_cons_self ..)
  refine keep ?_ next
  intro X hx
  simp only [List.mem_cons] at hx ⊢
  exact hx.imp_right (fun q => q.imp_right (fun t => Or.inr (Or.inr t)))

private def putRaw (sc : A.Scoped (k+1)) (h : law A 2 3 4 ∈ Γ) (raw : mem 0 3 ∈ Γ)
    (eq : sameAt 1 0 ∈ Γ) (yes : atArg A 1 4 ∈ Γ) (bad : (mem 0 2).neg ∈ Γ) :
    Der (n+k+4) 0 Γ := by
  apply read (i := 0) (by omega) h
  apply unpack (List.mem_cons_self ..)
  apply split (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  · apply split (List.mem_cons_self ..)
    · exact clash (A := mem 0 3) (by simp [raw]) (List.mem_cons_self ..)
    · exact transfer (i := 1) (j := 0) (r := 4) sc (by omega) (by omega) (by omega)
        (by simp [eq]) (Or.inl ⟨rfl,rfl⟩) (by simp [yes]) (List.mem_cons_self ..)
  · exact clash (A := (mem 0 2).neg) (by simp [bad]) (List.mem_cons_self ..)

def forward (sc : A.Scoped (k+1)) (h : law A 1 2 3 ∈ Γ) (pos : belongsAt 0 1 ∈ Γ)
    (bad : (conj (belongsAt 0 2) (atArg A 0 3)).neg ∈ Γ) : Der (n+k+3) 0 Γ := by
  apply openBelongs pos
  have deny := upMem bad
  change (conj (belongsAt 0 2).lift (atArg A 0 3).lift).neg ∈ _ at deny
  rw [liftBelongs, liftArg] at deny
  apply unpackRaw (upLaw h) (List.mem_cons_self ..)
  apply split (tail (tail deny))
  · exact fromWitness (i := 1) (j := 3) (u := 0) (by omega)
      (List.mem_cons_of_mem _ (List.mem_cons_self ..)) (tail (tail (List.mem_cons_self ..)))
      (List.mem_cons_self ..)
  · exact transfer (i := 0) (j := 1) (r := 4) sc (by omega) (by omega) (by omega)
      (tail (tail (List.mem_cons_self ..))) (Or.inr ⟨rfl,rfl⟩)
      (tail (List.mem_cons_self ..)) (List.mem_cons_self ..)

def backward (sc : A.Scoped (k+1)) (h : law A 1 2 3 ∈ Γ)
    (pos : conj (belongsAt 0 2) (atArg A 0 3) ∈ Γ) (bad : (belongsAt 0 1).neg ∈ Γ) :
    Der (n+k+3) 0 Γ := by
  apply unpack pos
  apply openBelongs (i := 0) (j := 2) (List.mem_cons_self ..)
  simp only [List.map_cons, liftArg]
  apply assertMem (i := 0) (j := 2) (by omega) (by omega)
  · exact putRaw sc (List.mem_cons_of_mem _ (tail (upLaw h)))
      (List.mem_cons_of_mem _ (List.mem_cons_self ..)) (tail (List.mem_cons_self ..))
      (tail (tail (List.mem_cons_self ..))) (List.mem_cons_self ..)
  exact fromWitness (i := 1) (j := 2) (u := 0) (by omega) (List.mem_cons_self ..)
    (tail (List.mem_cons_self ..)) (List.mem_cons_of_mem _ (tail (moreDenied bad)))

def body (A : ZF.Formula) :=
  all ((belongsAt 0 1).iff (conj (belongsAt 0 2) (atArg A 0 3)))

theorem translate (A : ZF.Formula) :
    embed (templates.translate (ZF.separationTemplate A)) = all (ex (body A)) := by
  have e : templates.translate (A.rename (slots 0 3)) = matrix A 0 3 :=
    templates.rename A (slots 0 3)
  change all (ex (all ((belongsAt 0 1).iff (conj (belongsAt 0 2)
    (embed (templates.translate (A.rename (slots 0 3)))))))) = _
  rw [e]
  rfl

def separateAt (sc : A.Scoped (k+1)) (bad : (ex (body A)).neg ∈ Γ) :
    Der (n+k+1) 0 Γ := by
  have scope : (matrix A 0 2).Scoped (n+k+1+1) :=
    ZF.Formula.scoped_rename (templates.preservesScope sc)
      (fitsSlots (i := 0) (r := 2) (k := k) (by omega) (by omega))
  apply withSeparated (v := 0) (by omega) scope
  rw [rawLaw]
  apply instanceAt (A := (body A).rename (ZF.up Nat.succ)) (Nat.succ_pos _)
    (List.mem_cons_of_mem _ (upMem bad))
  rw [cancel]
  unfold body
  apply denyAll (List.mem_cons_self ..)
  simp only [List.map_cons, liftLaw]
  apply split (List.mem_cons_self ..)
  · apply denyImp (List.mem_cons_self ..)
    exact forward sc (tail (tail (List.mem_cons_of_mem _ (List.mem_cons_self ..))))
      (List.mem_cons_self ..) (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  · apply denyImp (List.mem_cons_self ..)
    exact backward sc (tail (tail (List.mem_cons_of_mem _ (List.mem_cons_self ..))))
      (List.mem_cons_self ..) (List.mem_cons_of_mem _ (List.mem_cons_self ..))

def separation (sc : A.Scoped (k+1)) : AxiomProof (.separation k A) := by
  intro n Γ bad
  unfold Target
  apply openSchema (k := k) (A := ZF.separationTemplate A) (mapped bad)
  intro Δ h
  rw [translate] at h
  apply denyAll h
  exact separateAt sc (List.mem_cons_self ..)

end TimeTravelZF.Aux.Selection
