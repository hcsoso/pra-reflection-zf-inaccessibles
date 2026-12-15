import TimeTravelZF.CollectedOutput

/-! Filter Q by the output predicate. The source set a is the first
parameter of this Separation instance. Collection skips that extra slot,
so the original parameters agree when the two derivations meet. -/
set_option autoImplicit false

namespace TimeTravelZF.Aux.Image
open F Der ZF.Bisimulation TimeTravelZF.Aux.Relation
open TimeTravelZF.Aux.Union (tail)

def criterion (A : ZF.Formula) :=
  ZF.Formula.ex (.conj (.mem 0 2) (skip A))

def imageLaw (D : ZF.Formula) (a r : Nat) :=
  all ((belongsAt 0 1).iff (output D 0 (a+2) (r+2)))

variable {n k : Nat} {A D : ZF.Formula} {Γ : Ctx}

theorem criterionScope (sc : A.Scoped (k+2)) : (criterion A).Scoped (k+2) := by
  have h : (skip A).Scoped (k+3) :=
    ZF.Formula.scoped_rename sc (slotsFit (i := 0) (j := 1) (r := 3) (by omega) (by omega) (by omega))
  simp [criterion, h]

theorem filterBody (A : ZF.Formula) :
    Selection.body (criterion A) =
      all ((belongsAt 0 1).iff (conj (belongsAt 0 2) (output (templates.translate A) 0 3 4))) := by
  have e : ZF.up (Selection.slots 0 3) ∘ args 0 1 3 = args 0 1 5 := by
    funext t
    match t with | 0 | 1 | _+2 => rfl
  have matrix : Selection.atArg (criterion A) 0 3 = output (templates.translate A) 0 3 4 := by
    unfold Selection.atArg Selection.matrix criterion skip
    rw [ZF.ObjectTranslation.translate, ZF.ObjectTranslation.translate,
      ZF.ObjectTranslation.translate, templates.rename, ZF.Formula.rename, ZF.Formula.rename,
      ZF.ObjectTranslation.rename_atom templates.memScope, ZF.Formula.rename_comp, e]
    rfl
  unfold Selection.body
  rw [matrix]

theorem liftImage (D : ZF.Formula) :
    (ex (imageLaw D 0 1)).neg.lift = (ex (imageLaw D 1 2)).neg := by
  have e : ZF.up (ZF.up (ZF.up Nat.succ)) ∘ args 0 1 4 = args 0 1 5 := by
    funext t
    match t with | 0 | 1 | _+2 => rfl
  simp only [imageLaw, output, lift, all, F.iff, imp, rename, Agreement.renameBelongs,
    atPair, embed_rename, ZF.Formula.rename_comp, e]
  rfl

theorem translate (A : ZF.Formula) :
    embed (templates.translate (ZF.replacementTemplate A)) =
      all ((functional (templates.translate A) 0 1).imp (ex (imageLaw (templates.translate A) 0 1))) := by
  let E := fun i j r => embed (templates.translate (A.rename (args i j r)))
  have e (i j r : Nat) : E i j r = atPair (templates.translate A) i j r := by
    unfold E atPair
    rw [templates.rename]
  change all ((all ((belongsAt 0 1).imp
    (ex (conj (E 1 0 3) (all ((E 2 0 4).imp (sameAt 0 1))))))).imp
      (ex (all ((belongsAt 0 1).iff (ex (conj (belongsAt 0 3) (E 0 1 4))))))) = _
  rw [e, e, e]
  rfl

theorem filterFits (sc : A.Scoped (k+2)) :
    (ex (Selection.body (criterion A))).Fits (n+k+2) 0 := by
  have wide : (criterion A).Scoped (n+k+2) :=
    Nat.le_trans (criterionScope sc) (by omega)
  have h := embed_fits (templates.preservesScope
    (ZF.scoped_separationTemplate (n := n+k+1) wide)) 0
  rw [Selection.translate] at h
  simp only [all, Fits, obj, num] at h ⊢
  omega

private def compare (sc : A.Scoped (k+2))
    (bound : Collection.bound (skip (templates.translate A)) 1 2 2 ∈ Γ)
    (law : functional (templates.translate A) 2 3 ∈ Γ)
    (h : Selection.body (criterion A) ∈ Γ)
    (bad : (imageLaw (templates.translate A) 1 2).neg ∈ Γ) : Der (n+k+3) 0 Γ := by
  rw [filterBody] at h
  unfold imageLaw at bad
  apply compareAll h bad
  apply trim (List.mem_cons_self ..) (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  exact collected sc (tail (upBound bound)) (tail (upFunctional law)) (List.mem_cons_self ..)
    (List.mem_cons_of_mem _ (List.mem_cons_self ..))

private def filterSet (sc : A.Scoped (k+2))
    (bound : Collection.bound (skip (templates.translate A)) 0 1 1 ∈ Γ)
    (law : functional (templates.translate A) 1 2 ∈ Γ)
    (bad : (ex (imageLaw (templates.translate A) 1 2)).neg ∈ Γ) : Der (n+k+2) 0 Γ := by
  refine cut (filterFits sc) ?_ (Selection.separateAt (k := k+1)
    (criterionScope sc) (List.mem_cons_self ..))
  apply witness (A := Selection.body (criterion A)) (List.mem_cons_self ..)
  apply instanceAt (A := (imageLaw (templates.translate A) 1 2).rename (ZF.up Nat.succ))
    (Nat.succ_pos _) (List.mem_cons_of_mem _ (upMem (List.mem_cons_of_mem _ bad)))
  rw [cancel]
  exact compare sc (upBound (List.mem_cons_of_mem _ bound))
    (upFunctional (List.mem_cons_of_mem _ law))
    (List.mem_cons_of_mem _ (List.mem_cons_self ..)) (List.mem_cons_self ..)

def replacement (sc : A.Scoped (k+2)) : AxiomProof (.replacement k A) := by
  intro n Γ bad
  unfold Target
  apply openSchema (k := k) (A := ZF.replacementTemplate A) (mapped bad)
  intro Δ h
  rw [translate] at h
  apply challenge h
  have ok : (skip (templates.translate A)).Scoped (n+k+1+2) :=
    ZF.Formula.scoped_rename (templates.preservesScope sc)
      (slotsFit (i := 0) (j := 1) (r := 3) (by omega) (by omega) (by omega))
  apply Collection.choose (a := 0) (by omega) ok
  simp only [List.map_cons, liftFunctional, liftImage]
  exact filterSet sc (List.mem_cons_self ..) (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    (tail (List.mem_cons_self ..))

end TimeTravelZF.Aux.Image
