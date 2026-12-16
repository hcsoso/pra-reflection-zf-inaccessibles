import TimeTravelZF.SeparationBridge

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Source.Schema
open Arithmetic Arithmetic.Program Coding Stopping Lowering ZF ZF.Bisimulation Clause Skeleton

def liftRaw (a : Program 2) :=
  formP (selectMatrix 0 2 a) 1 (separation 0 dummy).lift

theorem liftRaw_eq {ρ : Fin 2 → Nat} {a : Program 2} {A : Formula} (ha : a.eval ρ = A.code) :
    (liftRaw a).eval ρ = formulaCode (Selection.law A 0 1 2).ex.lift := by
  have h := Skeleton.rename (Selection.matrix A 0 2) (separation 0 dummy)
    (d := 0) (e := 1) Nat.succ (fun _ => rfl)
  rw [root] at h
  change fill _ 1 (separation 0 dummy).lift = (separation _ _).lift at h
  rw [liftRaw, form_eq (selectMatrix_eq ha 0 2), h, separation, Selection.rawLaw]

theorem raw_fits {A : Formula} {k : Nat} (sc : A.Scoped (k+1)) :
    (Selection.law A 0 1 2).ex.Fits (k+1) 0 := by
  have scope : (Selection.matrix A 0 2).Scoped (k+1+1) :=
    Formula.scoped_rename (templates.preservesScope sc)
      (Selection.fitsSlots (i := 0) (r := 2) (k := k) (by omega) (by omega))
  rw [← Selection.rawLaw]
  exact Relation.fitSep scope (Nat.succ_pos _)

def CompareOK (f : Program 2) : Prop :=
  ∀ {k : Nat} {A : Formula}, A.Scoped (k+1) →
    Realizes (f.eval (two A.code k)) (k+2) [Selection.law A 0 1 2, (Selection.body A).neg]

def selectionWith (f : Program 2) :=
  let a : Program 2 := .proj 0
  let b := base (templateOf separationCode)
  let raw := selectRaw a
  bridge (extract raw) (liftRaw a) (renderP b)
    (bodyP (renderP (formulaLift.apply₁ b))) raw f

theorem selection_ok {f : Program 2} (hf : CompareOK f) :
    AtBase 1 separationTemplate (selectionWith f) := by
  intro k A sc
  let ρ := two A.code k
  let D := inside (separationTemplate A)
  have ha : (.proj 0 : Program 2).eval ρ = A.code := rfl
  have raw := selectRaw_ok ha sc
  have hb := base_eval (A := D) (sep_template A k)
  have e : image D = (Selection.body A).ex := by
    have h := Selection.translate A
    change (image D).neg.ex.neg = (Selection.body A).ex.neg.ex.neg at h
    exact F.neg.inj (F.ex.inj (F.neg.inj h))
  have hb' := rendered hb
  rw [e] at hb'
  have shifted : image D.lift = (Selection.body A).ex.lift := by
    have h : image D.lift = (image D).lift := (List.cons.inj (target_lift templates [D])).1
    rw [h,e]
  have sh : (bodyP (renderP (formulaLift.apply₁ (base (templateOf separationCode))))).eval ρ =
      formulaCode ((Selection.body A).rename (up Nat.succ)) := by
    have l : (formulaLift.apply₁ (base (templateOf separationCode))).eval ρ = D.lift.code := by
      rw [app₁, hb, eval_formulaLift]
    rw [eval_bodyP, rendered l, shifted]
    change Lowering.body (node 10 _) = _
    rw [body_node]
  rw [show image (inside (separationTemplate A)) = _ from e]
  exact bridge_ok (extract_eq raw) (liftRaw_eq ha) hb' sh (raw_fits sc) raw (hf sc)

end TimeTravelZF.Aux.Replay.Numeric.Source.Schema
