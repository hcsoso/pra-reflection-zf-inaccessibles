import TimeTravelZF.SchemaInstances

/-! A free slot is either a specified representative or an old
parameter. A change of representative leaves every parameter alone. -/
set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Source.Schema
open Arithmetic Arithmetic.Program Coding Stopping Lowering ZF ZF.Bisimulation Clause Matrix

def offset (r : Nat) := add.apply₂ (.proj 0 : Program 2) (constNat 2 r)

def prepend (i : Nat) (p : Program 2) : Program 2 :=
  let x : Program 2 := .proj 0
  ifZero.apply₃ x (constNat 2 i) (p.apply₂ (pred.apply₁ x) (.proj 1))

theorem offset_eq (r t : Nat) : (offset r).eval (two t 0) = t+r := by
  rw [offset, app₂, project, first₂, eval_constNat, eval_add]

theorem prepend_eq {p : Program 2} {σ : Nat → Nat} (h : ∀ t, p.eval (two t 0) = σ t)
    (i t : Nat) : (prepend i p).eval (two t 0) = ZF.push i σ t := by
  simp only [prepend, app₃, app₂, app₁, project, first₂, last₂, eval_pred, eval_ifZero,
    eval_constNat, h]
  cases t <;> rfl

def atSlots (p a : Program 2) := (formulaRename p).apply₂ a (constNat 2 0)

theorem atSlots_eq {p a : Program 2} {A : Formula} {ρ : Fin 2 → Nat} {σ : Nat → Nat}
    (hp : ∀ t, p.eval (two t 0) = σ t) (ha : a.eval ρ = A.code) :
    (atSlots p a).eval ρ = (A.rename σ).code := by
  rw [atSlots, app₂, ha, eval_constNat, eval_formulaRename,
    show (fun t => p.eval (two t 0)) = σ from funext hp]

def selectP (i r : Nat) := prepend i (offset r)
def relationP (i j r : Nat) := prepend i (selectP j r)

theorem select_eq (i r t : Nat) :
    (selectP i r).eval (two t 0) = Selection.slots i r t :=
  prepend_eq (offset_eq r) i t

theorem relation_eq (i j r t : Nat) :
    (relationP i j r).eval (two t 0) = Relation.args i j r t :=
  prepend_eq (select_eq j r) i t

def translated (a : Program 2) := (translate templates).apply₁ a

theorem translated_eq {a : Program 2} {A : Formula} {ρ : Fin 2 → Nat}
    (ha : a.eval ρ = A.code) :
    (translated a).eval ρ = (templates.translate A).code := by
  rw [translated, app₁, ha, eval_translate]

def selectMatrix (i r : Nat) (a : Program 2) := atSlots (selectP i r) (translated a)
def collectMatrix (a : Program 2) := atSlots (relationP 0 1 3) (translated a)

theorem selectMatrix_eq {a : Program 2} {A : Formula} {ρ : Fin 2 → Nat}
    (ha : a.eval ρ = A.code) (i r : Nat) :
    (selectMatrix i r a).eval ρ = (Selection.matrix A i r).code :=
  atSlots_eq (select_eq i r) (translated_eq ha)

theorem collectMatrix_eq {a : Program 2} {A : Formula} {ρ : Fin 2 → Nat}
    (ha : a.eval ρ = A.code) :
    (collectMatrix a).eval ρ = (Image.skip (templates.translate A)).code :=
  atSlots_eq (relation_eq 0 1 3) (translated_eq ha)

def compareWith (m a b g : Program 2) (x y : Nat) :=
  weakenP (m.apply₂ (pairCode.apply₂ a b) (constNat 2 (pair x y))) g

theorem compare_ok {a b g : Program 2} {ρ : Fin 2 → Nat} {x y n : Nat}
    {A B : Formula} {Γ : Ctx}
    (ha : a.eval ρ = A.code) (hb : b.eval ρ = B.code)
    (hg : g.eval ρ = listCode formulaCode Γ) (h : Match n x y A B)
    (eq : sameAt x y ∈ Γ) (pos : image A ∈ Γ) (neg : (image B).neg ∈ Γ) :
    Realizes ((compareWith matrixP a b g x y).eval ρ) n Γ := by
  unfold compareWith
  refine import_ok (Δ := ctx3 x y A B) hg ?_ ?_
  · rw [app₂, app₂, ha, hb, eval_pairCode, eval_constNat]
    exact eval_matrixP h
  · intro X hx
    simp only [ctx3, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact eq
    · exact pos
    · exact neg

def transfer (i j r : Nat) (a g : Program 2) :=
  compareWith matrixP (atSlots (selectP i r) a) (atSlots (selectP j r) a) g 1 0

theorem transfer_ok {a g : Program 2} {ρ : Fin 2 → Nat} {A : Formula} {Γ : Ctx}
    {n k i j r : Nat} (ha : a.eval ρ = A.code) (hg : g.eval ρ = listCode formulaCode Γ)
    (sc : A.Scoped (k+1)) (hi : i < n) (hj : j < n) (hr : k+r ≤ n)
    (eq : sameAt 1 0 ∈ Γ) (order : (i = 1 ∧ j = 0) ∨ (i = 0 ∧ j = 1))
    (yes : Selection.atArg A i r ∈ Γ) (no : (Selection.atArg A j r).neg ∈ Γ) :
    Realizes ((transfer i j r a g).eval ρ) n Γ := by
  have changeArg (u : Nat) : image (A.rename (Selection.slots u r)) = Selection.atArg A u r :=
    congrArg F.embed (templates.rename A _)
  rw [← changeArg] at yes no
  refine compare_ok (atSlots_eq (select_eq i r) ha) (atSlots_eq (select_eq j r) ha) hg
    (renamed A sc _ _ (Selection.fitsSlots hi hr) (Selection.fitsSlots hj hr) ?_) eq yes no
  rintro (_|t) _
  · exact Or.inr order
  · exact Or.inl rfl

end TimeTravelZF.Aux.Replay.Numeric.Source.Schema
