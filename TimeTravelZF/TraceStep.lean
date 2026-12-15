import TimeTravelZF.TraceBase

/-! Instantiation and transport of a trace step. A successor assertion
can change its predecessor even if another slot names that same object. -/
set_option autoImplicit false

namespace TimeTravelZF.Aux.Trace
open F Der Rows
open TimeTravelZF.Aux.Union (tail)

variable {n m f g p x y z i j u v w : Nat} {Γ : Ctx} {o : Op}

def openThree {A B C : F} (yes : ex (ex (conj A (conj B C))) ∈ Γ)
    (next : Der (n+2) m (A :: B :: C :: (Γ.map lift).map lift)) : Der n m Γ := by
  apply witness yes
  apply openBoth (List.mem_cons_self ..)
  apply unpack (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  refine keep ?_ next
  intro X h
  simp only [List.map_cons, List.mem_cons] at h ⊢
  rcases h with rfl | rfl | rfl | old <;> simp_all only [or_true, true_or, eq_self]

def changePred (hi : i < n) (hj : j < n) (hy : y < n)
    (e : sameAt i j ∈ Γ) (s : successor y j ∈ Γ) (bad : (successor y i).neg ∈ Γ) :
    Der n m Γ := by
  let σ := ZF.push j (fun _ => y)
  let τ := ZF.push i (fun _ => y)
  have showAt (a : Nat) :
      embed ((ZF.Bisimulation.templates.translate (ZF.Omega.successor 0 1)).rename
        (ZF.push a (fun _ => y))) = successor y a := by
    rw [← ZF.Bisimulation.templates.rename]
    rfl
  rw [← showAt] at s bad
  refine transportMatrix (A := ZF.Omega.successor 0 1) (σ := σ) (τ := τ) (k := 2)
    (ZF.Omega.scoped_successor (by decide) (by decide)) ?_ ?_ ?_ e s bad
  · intro r _
    cases r
    · exact hj
    · exact hy
  · intro r _
    cases r
    · exact hi
    · exact hy
  · intro r _
    cases r
    · exact Or.inr (Or.inr ⟨rfl,rfl⟩)
    · exact Or.inl rfl

namespace Op

def changeValue (hx : x < n) (hv : v < n) (hw : w < n) (hu : u < n)
    (e : sameAt v w ∈ Γ) (s : o.step x w u ∈ Γ) (bad : (o.step x v u).neg ∈ Γ) :
    Der n m Γ := by
  cases o
  · exact changePred hv hw hu e s bad
  · exact Relation.add.move hw hx hu hv hx hu e (Or.inr (Or.inr ⟨rfl,rfl⟩))
      (Or.inl rfl) (Or.inl rfl) s bad

def readStep (hi : i < n) (hv : v < n) (stepsAt : o.steps f x y ∈ Γ)
    (member : belongsAt i y ∈ Γ) (a : entry f i v ∈ Γ)
    (next : Der n m (o.advance f x i v :: Γ)) : Der n m Γ := by
  unfold steps at stepsAt
  apply useAll hi stepsAt
  simp only [inst, all, imp, entry, rename, Agreement.renameBelongs, Relation.renameTest,
    renAdvance, ZF.push_zero, ZF.push_succ, ZF.up_succ, ZF.up_zero, id_eq]
  apply useAll (A := (belongsAt (i+1) (y+1)).imp
    ((entry (f+1) (i+1) 0).imp (o.advance (f+1) (x+1) (i+1) 0))) hv (List.mem_cons_self ..)
  simp only [inst, imp, entry, rename, Agreement.renameBelongs, Relation.renameTest,
    renAdvance, ZF.push_zero, ZF.push_succ, id_eq]
  apply useImp (List.mem_cons_self ..) (tail member)
  apply useImp (List.mem_cons_self ..) (List.mem_cons_of_mem _ (tail a))
  refine keep ?_ next
  intro X h
  exact List.mem_cons.mpr ((List.mem_cons.mp h).imp_right (fun q => List.mem_cons_of_mem _ (tail q)))

def giveAdvance (hj : j < n) (hu : u < n) (bad : (o.advance g x i v).neg ∈ Γ)
    (succ : Der n m ((successor j i).neg :: Γ))
    (output : Der n m ((entry g j u).neg :: Γ))
    (update : Der n m ((o.step x v u).neg :: Γ)) : Der n m Γ := by
  unfold advance at bad
  apply instanceAt hj bad
  simp only [inst, entry, rename, renSucc, Relation.renameTest, renStep, ZF.push_zero,
    ZF.push_succ, ZF.up_succ, ZF.up_zero, id_eq]
  apply instanceAt hu (List.mem_cons_self ..)
  simp only [inst, rename, renSucc, Relation.renameTest, renStep,
    ZF.push_zero, ZF.push_succ, id_eq]
  apply split (List.mem_cons_self ..)
  · refine keep ?_ succ
    intro X h
    exact List.mem_cons.mpr ((List.mem_cons.mp h).imp_right (fun q => tail q))
  apply split (List.mem_cons_self ..)
  · refine keep ?_ output
    intro X h
    exact List.mem_cons.mpr ((List.mem_cons.mp h).imp_right (fun q => List.mem_cons_of_mem _ (tail q)))
  · refine keep ?_ update
    intro X h
    exact List.mem_cons.mpr ((List.mem_cons.mp h).imp_right (fun q => List.mem_cons_of_mem _ (tail q)))

def copyBase (hg : g < n) (h : added g f p ∈ Γ) (a : o.base f x ∈ Γ)
    (bad : (o.base g x).neg ∈ Γ) : Der n m Γ := by
  unfold base at a
  apply openThree a
  have deny := upMem (upMem bad)
  have add := upMem (upMem h)
  simp only [lift, rename, renBase, renameAdded] at deny add
  apply giveBase (i := 1) (v := 0) (by omega) (by omega)
    (List.mem_cons_self ..) (tail (List.mem_cons_self ..)) (List.mem_cons_of_mem _ (tail deny))
  exact keepEntry (Nat.add_lt_add_right hg 2) (tail (tail add))
    (tail (List.mem_cons_self ..)) (List.mem_cons_self ..)

def copyAdvance (hg : g < n) (h : added g f p ∈ Γ) (a : o.advance f x i v ∈ Γ)
    (bad : (o.advance g x i v).neg ∈ Γ) : Der n m Γ := by
  unfold advance at a
  apply openThree a
  have deny := upMem (upMem bad)
  have add := upMem (upMem h)
  simp only [lift, rename, renAdvance, renameAdded] at deny add
  apply giveAdvance (j := 1) (u := 0) (by omega) (by omega) (List.mem_cons_of_mem _ (tail deny))
  · exact clash (List.mem_cons_of_mem _ (List.mem_cons_self ..)) (List.mem_cons_self ..)
  · exact keepEntry (Nat.add_lt_add_right hg 2) (tail (tail add))
      (tail (List.mem_cons_self ..)) (List.mem_cons_self ..)
  · exact clash (List.mem_cons_of_mem _ (tail (List.mem_cons_self ..))) (List.mem_cons_self ..)

end Op
end TimeTravelZF.Aux.Trace
