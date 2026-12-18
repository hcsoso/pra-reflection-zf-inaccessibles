import TimeTravelZF.BoundaryTower
set_option autoImplicit false
namespace TimeTravelZF.Aux.Boundary
open F Der
variable {n m i j u x y : Nat} {Γ : Ctx}

open ZF.Bisimulation Agreement
open TimeTravelZF.Aux.Union (tail)
variable {a f q : Nat}

def graph (x y f : Nat) := image (ZF.Boundary.relates f x y)
def answer (x q f : Nat) := ex (conj (belongsAt 0 (q+1)) (graph (x+1) 0 (f+1)))

theorem renameGraph (σ : Nat → Nat) (x y f : Nat) :
    (graph x y f).rename σ = graph (σ x) (σ y) (σ f) := by
  unfold graph image
  rw [embed_rename, ← ZF.ObjectTranslation.rename]
  rfl

theorem renameAnswer (σ : Nat → Nat) (x q f : Nat) :
    (answer x q f).rename σ = answer (σ x) (σ q) (σ f) := by
  simp only [answer,rename,renameBelongs,renameGraph]
  rfl

/-- Vary just the first argument of an interpreted ternary relation.
The two fixed arguments may be equal to either representative. -/
structure Ternary (P : Nat → Nat → Nat → F) where
  matrix : ZF.Formula
  scopeOK : matrix.Scoped 3
  initial : image matrix = P 0 1 2
  move : ∀ σ i j k, (P i j k).rename σ = P (σ i) (σ j) (σ k)

def triple (x q f : Nat) := ZF.push x (ZF.push q (ZF.push f id))
variable {P : Nat → Nat → Nat → F}

theorem Ternary.atSlots (t : Ternary P) (x q f : Nat) :
    embed ((templates.translate t.matrix).rename (triple x q f)) = P x q f := by
  rw [← embed_rename]
  change (image t.matrix).rename _ = _
  rw [t.initial,t.move]
  rfl

theorem tripleBound (hi : i < n) (hq : q < n) (hf : f < n) :
    ∀ r, r < 3 → triple i q f r < n := by
  intro r hr
  match r with
  | 0 => exact hi
  | 1 => exact hq
  | 2 => exact hf
  | _+3 => omega

theorem Ternary.fits (t : Ternary P) (hi : i < n) (hq : q < n) (hf : f < n) :
    (P i q f).Fits n m := by
  rw [← t.atSlots]
  exact embed_fits (ZF.Formula.scoped_rename (templates.preservesScope t.scopeOK)
    (tripleBound hi hq hf)) m

def Ternary.change (t : Ternary P) (hi : i < n) (hj : j < n) (hq : q < n) (hf : f < n)
    (eq : sameAt i j ∈ Γ) (yes : P i q f ∈ Γ) (no : (P j q f).neg ∈ Γ) : Der n m Γ := by
  rw [← t.atSlots] at yes no
  refine transportMatrix t.scopeOK (tripleBound hi hq hf) (tripleBound hj hq hf)
    ?_ eq yes no
  intro r _
  cases r with
  | zero => exact Or.inr (Or.inl ⟨rfl,rfl⟩)
  | succ => exact Or.inl rfl

def inputGraph : Ternary graph :=
  ⟨ZF.Boundary.relates 2 0 1, by decide, rfl, renameGraph⟩

def outputGraph : Ternary (fun y x f => graph x y f) :=
  ⟨ZF.Boundary.relates 2 1 0, by decide, rfl, fun σ y x f => renameGraph σ x y f⟩

def inputAnswer : Ternary answer :=
  ⟨.ex (.conj (.mem 0 2) (ZF.Boundary.relates 3 1 0)), by decide, rfl, renameAnswer⟩
def Ternary.reverse (t : Ternary P) (hi : i < n) (hj : j < n) (hq : q < n) (hf : f < n)
    (eq : sameAt i j ∈ Γ) (yes : P j q f ∈ Γ) (no : (P i q f).neg ∈ Γ) : Der n m Γ := by
  rw [← t.atSlots] at yes no
  refine transportMatrix t.scopeOK (tripleBound hj hq hf) (tripleBound hi hq hf)
    ?_ eq yes no
  intro r _
  cases r with
  | zero => exact Or.inr (Or.inr ⟨rfl,rfl⟩)
  | succ => exact Or.inl rfl
end TimeTravelZF.Aux.Boundary
