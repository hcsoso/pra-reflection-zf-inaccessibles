import TimeTravelZF.FunctionalImage

/-! Choose Q before the input is known. A purported output is first
transported to a raw input, then compared with the output found in Q. -/
set_option autoImplicit false

namespace TimeTravelZF.Aux.Image
open F Der ZF.Bisimulation TimeTravelZF.Aux.Relation
open TimeTravelZF.Aux.Union (tail)

def skip (D : ZF.Formula) := D.rename (args 0 1 3)
def output (D : ZF.Formula) (y a r : Nat) :=
  ex (conj (belongsAt 0 (a+1)) (atPair D 0 (y+1) (r+1)))

variable {n k i j r : Nat} {A D : ZF.Formula} {Γ : Ctx}

theorem slotsFit (hi : i < n) (hj : j < n) (hr : k+r ≤ n) :
    ∀ t, t < k+2 → args i j r t < n := by
  intro t ht
  match t with
  | 0 => exact hi
  | 1 => exact hj
  | t+2 => change t+r < _; omega

theorem skipPair (D : ZF.Formula) (i j r : Nat) :
    atPair (skip D) i j r = atPair D i j (r+1) := by
  have e : args i j r ∘ args 0 1 3 = args i j (r+1) := by
    funext t
    match t with
    | 0 | 1 => rfl
    | t+2 => change (t+1)+r = t+(r+1); omega
  unfold atPair skip
  rw [ZF.Formula.rename_comp, e]

private def changeInput (sc : A.Scoped (k+2)) (eq : sameAt 1 0 ∈ Γ)
    (pos : atPair (templates.translate A) 1 2 6 ∈ Γ)
    (next : Der (n+k+6) 0 (atPair (templates.translate A) 0 2 6 :: Γ)) :
    Der (n+k+6) 0 Γ := by
  have h₁ := slotsFit (n := n+k+6) (k := k) (r := 6) (i := 1) (j := 2)
    (by omega) (by omega) (by omega)
  have h₀ := slotsFit (n := n+k+6) (k := k) (r := 6) (i := 0) (j := 2)
    (by omega) (by omega) (by omega)
  refine cut (embed_fits (ZF.Formula.scoped_rename (templates.preservesScope sc) h₀) 0) next ?_
  refine transportMatrix sc h₁ h₀ ?_ (List.mem_cons_of_mem _ eq)
    (List.mem_cons_of_mem _ pos) (List.mem_cons_self ..)
  intro t _
  cases t with
  | zero => exact Or.inr (Or.inl ⟨rfl, rfl⟩)
  | succ => exact Or.inl rfl

private def findOutput (bound : Collection.bound (skip D) 4 5 5 ∈ Γ)
    (law : functional D 5 6 ∈ Γ) (member : mem 0 5 ∈ Γ)
    (pos : atPair D 0 2 6 ∈ Γ) (bad : (belongsAt 2 4).neg ∈ Γ) :
    Der (n+6) 0 Γ := by
  have first : atPair (skip D) 0 2 5 ∈ Γ := by rw [skipPair]; exact pos
  apply Collection.lookup (x := 0) (y := 2) (by omega) (by omega) bound member first
  rw [skipPair]
  apply denyBelongs (i := 3) (j := 5) (u := 0) (by omega) (moreDenied bad)
    (List.mem_cons_self ..)
  exact coincide (u := 1) (y := 3) (v := 0) (a := 6) (r := 7) (by omega) (by omega)
    (by omega) (List.mem_cons_of_mem _ (upFunctional law))
    (List.mem_cons_of_mem _ (upTwo member)) (List.mem_cons_of_mem _ (upPair pos))
    (tail (List.mem_cons_self ..)) (List.mem_cons_self ..)

theorem upBound {a q : Nat} {B C : F} (h : Collection.bound D q a r ∈ Γ) :
    Collection.bound D (q+1) (a+1) (r+1) ∈ B :: C :: Γ.map lift := by
  rw [← Collection.liftBound]
  exact upTwo h

def collected (sc : A.Scoped (k+2))
    (bound : Collection.bound (skip (templates.translate A)) 2 3 3 ∈ Γ)
    (law : functional (templates.translate A) 3 4 ∈ Γ)
    (pos : output (templates.translate A) 0 3 4 ∈ Γ)
    (bad : (belongsAt 0 2).neg ∈ Γ) : Der (n+k+4) 0 Γ := by
  unfold output at pos
  apply openBoth pos
  apply openBelongs (i := 0) (j := 4) (List.mem_cons_self ..)
  apply changeInput sc (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    (upPair (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
  exact findOutput (List.mem_cons_of_mem _ (upBound (upBound bound)))
    (List.mem_cons_of_mem _ (upFunctional (upFunctional law)))
    (List.mem_cons_of_mem _ (List.mem_cons_self ..)) (List.mem_cons_self ..)
    (List.mem_cons_of_mem _ (moreDenied (moreDenied bad)))

end TimeTravelZF.Aux.Image
