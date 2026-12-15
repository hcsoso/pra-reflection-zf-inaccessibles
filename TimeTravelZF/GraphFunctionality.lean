import TimeTravelZF.GraphTransport
import TimeTravelZF.VariableRows

/-! Read an arbitrary trace at its terminal index. Functionality is
needed only here, after an entry at an equivalent index has been found. -/
set_option autoImplicit false

namespace TimeTravelZF.Aux.Trace
open F Der Rows
open TimeTravelZF.Aux.Union (tail)

abbrev entry := Relation.entry.test
def uniqueAt (f i v : Nat) := all ((entry (f+1) (i+1) 0).imp (sameAt 0 (v+1)))
def totalAt (f i : Nat) := ex (conj (entry (f+1) (i+1) 0) (uniqueAt (f+1) (i+1) 0))
def functional (f y : Nat) := all ((alternative 0 (y+1)).imp (totalAt (f+1) 0))
def covered (f y : Nat) := all ((belongsAt 0 (f+1)).imp
  (ex (ex (conj (alternative 1 (y+3)) (Relation.ordered.test 1 0 2)))))
def graph (f y : Nat) := conj (covered f y) (functional f y)

theorem translateGraph (f y : Nat) :
    embed (ZF.Bisimulation.templates.translate (ZF.Omega.graph f y)) = graph f y := rfl

variable {n m f y i v u w : Nat} {Γ : Ctx}

theorem renameUnique (σ : Nat → Nat) (f i v : Nat) :
    (uniqueAt f i v).rename σ = uniqueAt (σ f) (σ i) (σ v) := by
  simp only [uniqueAt, entry, all, imp, rename, Relation.renameTest, renameSameAt]
  rfl

theorem renameTotal (σ : Nat → Nat) (f i : Nat) :
    (totalAt f i).rename σ = totalAt (σ f) (σ i) := by
  simp only [totalAt, entry, rename, Relation.renameTest, renameUnique]
  rfl

theorem moreEntry {B C : F} (h : entry f i v ∈ Γ) :
    entry (f+1) (i+1) (v+1) ∈ B :: C :: Γ.map lift := by
  unfold entry
  rw [← Relation.liftTest]
  exact upTwo h

def useUnique (hu : u < n) (h : uniqueAt f i v ∈ Γ) (yes : entry f i u ∈ Γ)
    (next : Der n m (sameAt u v :: Γ)) : Der n m Γ := by
  unfold uniqueAt at h
  apply useAll hu h
  simp only [inst, entry, imp, rename, Relation.renameTest, renameSameAt, ZF.push_zero,
    ZF.push_succ, id_eq]
  apply useImp (List.mem_cons_self ..) (List.mem_cons_of_mem _ yes)
  refine keep ?_ next
  intro X p
  exact List.mem_cons.mpr ((List.mem_cons.mp p).imp_right (fun q => List.mem_cons_of_mem _ q))

def compareValues (hu : u < n) (hw : w < n) (h : totalAt f i ∈ Γ)
    (a : entry f i u ∈ Γ) (b : entry f i w ∈ Γ) (bad : (sameAt u w).neg ∈ Γ) :
    Der n m Γ := by
  unfold totalAt at h
  apply openBoth h
  apply useUnique (f := f+1) (i := i+1) (v := 0) (u := u+1) (by omega)
    (List.mem_cons_of_mem _ (List.mem_cons_self ..)) (moreEntry a)
  apply useUnique (f := f+1) (i := i+1) (v := 0) (u := w+1) (by omega)
    (tail (List.mem_cons_self ..)) (List.mem_cons_of_mem _ (moreEntry b))
  exact sameJoin (a := u+1) (b := 0) (c := w+1) (by omega) (by omega) (by omega)
    (List.mem_cons_of_mem _ (List.mem_cons_self ..)) (List.mem_cons_self ..)
    (tail (tail (shiftDeny (liftSame ..) bad)))

def terminal (hy : y < n) (hu : u < n) (hw : w < n) (h : graph f y ∈ Γ)
    (a : entry f y u ∈ Γ) (b : entry f y w ∈ Γ) (bad : (sameAt u w).neg ∈ Γ) :
    Der n m Γ := by
  unfold graph functional at h
  apply unpack h
  apply useAll hy (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  simp only [inst, imp, alternative, rename, Agreement.renameBelongs, renameSameAt,
    renameTotal, ZF.push_zero, ZF.push_succ, id_eq]
  apply split (List.mem_cons_self ..)
  · apply doubleNeg (List.mem_cons_self ..)
    apply unpack (List.mem_cons_self ..)
    exact sameRefl hy (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  apply doubleNeg (List.mem_cons_self ..)
  exact compareValues hu hw (List.mem_cons_self ..) (List.mem_cons_of_mem _ (tail (tail a)))
    (List.mem_cons_of_mem _ (tail (tail b))) (List.mem_cons_of_mem _ (tail (tail bad)))

def readTerminal {t : Num} (hf : f < n) (hi : i < n) (hy : y < n) (hu : u < n) (hw : w < n)
    (h : graph f y ∈ Γ) (eq : sameAt i y ∈ Γ)
    (a : entry f i u ∈ Γ) (b : entry f y w ∈ Γ)
    (val : represents t u ∈ Γ) (bad : (represents t w).neg ∈ Γ) : Der n m Γ := by
  refine cut (Relation.entry.fits hf hy hu) ?_ (Relation.entry.moveMiddle hf hi hu hy
    (List.mem_cons_of_mem _ eq) (List.mem_cons_of_mem _ a) (List.mem_cons_self ..))
  apply assertSame hw hu
  · exact terminal hy hw hu (tail h) (tail b)
      (List.mem_cons_of_mem _ (List.mem_cons_self ..)) (List.mem_cons_self ..)
  exact readVariable hw hu (tail val) (List.mem_cons_self ..) (tail bad)

end TimeTravelZF.Aux.Trace
