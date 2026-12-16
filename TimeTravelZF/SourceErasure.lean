import TimeTravelZF.SourceActions

/-! Transport across a context equality has no effect on the extracted
tree. This matters at the three rules that cross an object binder. -/
set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Source
open ZF ZF.Bisimulation ZF.ObjectTranslation

variable {n : Nat} {Γ : Context} {d : Script} {A : Formula} {i : Nat}

def tree (d : Script) (ok : d.check n Γ = true) (sc : Script.ScopedContext n Γ) :=
  Der.erase (interpret interpreter d ok sc)

theorem target_lift (T : ObjectTranslation) (Γ : Context) :
    target T (Γ.map Formula.lift) = (target T Γ).map F.lift := by
  induction Γ with
  | nil => rfl
  | cons A Γ ih =>
    unfold target at *
    simp only [List.map_cons, ih, ObjectTranslation.rename, Formula.lift, F.lift, F.embed_rename]

theorem tr_inst (T : ObjectTranslation) (A : Formula) (i : Nat) :
    tr T (A.instantiate i) = (tr T A).inst i := by
  rw [tr, ObjectTranslation.instantiate, tr, F.inst, F.embed_rename]
  rfl

private theorem erase_mpr {Δ Ξ : Ctx} (h : Der n 0 Δ = Der n 0 Ξ)
    (e : Δ = Ξ) (d : Der n 0 Ξ) : (Eq.mpr h d).erase = d.erase := by
  subst Ξ
  rfl

private theorem fresh_erasure (d : Target (n+1) (Γ.map Formula.lift)) :
    Der.erase (interpreter.fresh (Γ := Γ) d) = freshTree (Γ.map F.embed) (Der.erase d) := by
  unfold interpreter
  simp only [erase_fresh]
  congr 1
  apply erase_mpr
  · exact congrArg (Der (n+1) 0) (shiftContext Γ).symm
  · exact (shiftContext Γ).symm

private theorem witness_erasure (h : A.ex ∈ Γ) (d : Target (n+1) (A :: Γ.map Formula.lift)) :
    Der.erase (interpreter.witness (A := A) h d) =
      Tree.witness (F.embed A) (Der.erase d) := by
  simp only [interpreter, transportRules, transportAt, Der.erase]
  congr 1
  apply erase_mpr
  all_goals simp only [shiftContext]

private theorem instance_erasure (hi : i < n) (h : A.ex.neg ∈ Γ)
    (d : Target n ((A.instantiate i).neg :: Γ)) :
    Der.erase (interpreter.instanceAt (A := A) hi h d) =
      Tree.instanceAt (F.embed A) i (Der.erase d) := by
  simp only [interpreter, transportRules, transportAt, Der.erase]
  congr 1
  refine Eq.trans (erase_mpr _ rfl _) ?_
  all_goals try apply erase_mpr
  all_goals simp only [F.inst, F.embed_rename]

theorem tree_fresh (ok : d.check (n+1) (Γ.map Formula.lift) = true)
    (sc : Script.ScopedContext n Γ) :
    tree (.arbitrary d) ok sc = freshTree (target templates Γ) (tree d ok sc.lift) := by
  change (Script.arbitrary d).check n Γ = true at ok
  conv => lhs; unfold tree; rw [interpret]; dsimp only
  erw [fresh_erasure]
  unfold tree target
  congr 1
  apply erase_mpr
  all_goals simp only [List.map_map, Function.comp_def, ObjectTranslation.lift]

theorem tree_witness (ok : (Script.witness A d).check n Γ = true)
    (sc : Script.ScopedContext n Γ) (child : d.check (n+1) (A :: Γ.map Formula.lift) = true)
    (scope : Script.ScopedContext (n+1) (A :: Γ.map Formula.lift)) :
    tree (.witness A d) ok sc = Tree.witness (tr templates A) (tree d child scope) := by
  conv => lhs; unfold tree; rw [interpret]; dsimp only
  erw [witness_erasure]
  unfold tree tr
  congr 1
  apply erase_mpr
  all_goals simp only [List.map_cons, List.map_map, Function.comp_def, ObjectTranslation.lift]

theorem tree_instance (ok : (Script.instanceAt A i d).check n Γ = true)
    (sc : Script.ScopedContext n Γ) (child : d.check n ((A.instantiate i).neg :: Γ) = true)
    (scope : Script.ScopedContext n ((A.instantiate i).neg :: Γ)) :
    tree (.instanceAt A i d) ok sc = Tree.instanceAt (tr templates A) i (tree d child scope) := by
  conv => lhs; unfold tree; rw [interpret]; dsimp only
  erw [instance_erasure]
  unfold tree tr
  congr 1
  apply erase_mpr
  all_goals simp only [List.map_cons, ObjectTranslation.instantiate]

end TimeTravelZF.Aux.Replay.Numeric.Source
