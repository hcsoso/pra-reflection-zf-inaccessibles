import TimeTravelZF.BoundaryCollect
set_option autoImplicit false
namespace TimeTravelZF.Aux.Boundary
open F Der
variable {n m i j u x y : Nat} {Γ : Ctx}

open ZF.Bisimulation TimeTravelZF.Aux.Relation
open TimeTravelZF.Aux.Union (tail)

def collectMatrix : ZF.Formula :=
  ZF.Formula.all (.ex (.conj (.mem 0 3) (.conj (ZF.Boundary.transitiveAt 0)
    (ZF.Formula.all ((ZF.Formula.mem 0 3).imp ((ZF.Formula.ex (.conj (.mem 0 5)
      (ZF.Boundary.relates 3 1 0))).imp (.ex (.conj (.mem 0 2)
        (ZF.Boundary.relates 3 1 0)))))))))

theorem collectAt (x u : Nat) :
    atPair (templates.translate collectMatrix) x u 0 = forGraphs x u := by
  rw [atPair, ← embed_rename]
  change (forGraphs 0 1).rename _ = _
  rw [renameGraphs]
  rfl

def replaceDomain (hu : u < n) (hi : i < n) (hj : j < n)
    (eq : sameAt i j ∈ Γ) (no : (forGraphs i u).neg ∈ Γ)
    (next : Der n m ((forGraphs j u).neg :: Γ)) : Der n m Γ := by
  have sc : collectMatrix.Scoped 2 := by decide
  have hs := Image.slotsFit (k := 0) (r := 0) hj hu (Nat.zero_le n)
  have ht := Image.slotsFit (k := 0) (r := 0) hi hu (Nat.zero_le n)
  have fit := embed_fits (ZF.Formula.scoped_rename (templates.preservesScope sc) hs) m
  change (atPair (templates.translate collectMatrix) j u 0).Fits n m at fit
  rw [collectAt] at fit
  refine cut fit ?_ next
  refine transportMatrix sc hs ht ?_ (List.mem_cons_of_mem _ eq) ?_ ?_
  · intro t _
    cases t with
    | zero => exact Or.inr (Or.inr ⟨rfl,rfl⟩)
    | succ => exact Or.inl rfl
  · rw [← collectAt j u]
    exact List.mem_cons_self ..
  · rw [← collectAt i u] at no
    exact List.mem_cons_of_mem _ no

def collection : Collects (localCollect 0) := by
  intro d m Γ r h bad
  apply denyAll (A := (belongsAt 0 1).imp (forGraphs 0 1)) bad
  apply denyImp (List.mem_cons_self ..)
  apply representative (u := 1) (x := 0) (by omega) (List.mem_cons_self ..)
  have no : (forGraphs 1 2).neg = (forGraphs 0 1).neg.lift := by
    simp only [lift,rename,renameGraphs]
  apply replaceDomain (u := 2) (i := 1) (j := 0) (by omega) (by omega) (by omega)
    (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    (by rw [no]; exact tail (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
  have c := upMem (upMem h)
  simp only [lift,renameCollect] at c
  exact lowCollect (a := 0) (u := 2) (by omega) (by omega)
    (tail (tail (tail (upMem (upMem r))))) (tail (tail (tail c)))
    (List.mem_cons_of_mem _ (List.mem_cons_self ..)) (List.mem_cons_self ..)

/-- The raw hypothesis has one roof request and one collection request
at each permanent boundary. It does not mention interpreted closure. -/
def hypothesis (k : Nat) := ex (tower (localCollect 0) k)

def universeProof (k : Nat) :
    Der 0 0 [(image (.ex (ZF.Boundary.tower k))).neg, hypothesis k] :=
  root collection k
end TimeTravelZF.Aux.Boundary
