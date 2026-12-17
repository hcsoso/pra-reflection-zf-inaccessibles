import TimeTravelZF.CounterLastTransition

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

namespace Script.Counter
open Script.Scan TreeScan
variable {n : Nat} {Δ : List (Formula n)} {p a l t x y s d : Term n}

namespace Evaluation
open TreeScan.Travel.Inputs
open TreeScan.Travel.Agreement.ProofTree.Depth.Ledger.Seal.Back.Uniform
variable {g b q w : Term n} {xs : List (Term n)} {P Q : Formula n}

open Template
variable {ρ : Rename.Slots n} {Γ Ω : List Pattern} {A : Pattern}

namespace Graph
open Extension
variable {B : Pattern} {m i j : Nat}


namespace Trace

namespace Decode
open Strict.Cycle (pair sides spec)
variable {u v f z k r l h : Nat}

namespace Insert
variable {F : Nat}

variable {mul : Bool} {X : Nat}

/-- Opening a counterexample to the transition rule adds two slots.
The older assumptions are all carried across those two binders. -/
def challenge (bad : (advances mul F X j).neg ∈ Γ)
    (sub : ∀ {Ω : List Pattern}, Pattern.mem 1 (j+2) ∈ Ω → entry (F+2) 1 0 ∈ Ω →
      (update mul (F+2) (X+2) 1 0).neg ∈ Ω →
      (∀ {A : Pattern}, A ∈ Γ → A.lift.lift ∈ Ω) → Derives (m+2) Ω) : Derives m Γ := by
  refine counterexample (A := every (implies (.mem 1 (j+2)) (atIndex mul (F+2) (X+2) 1))) bad ?_
  refine counterexample (.head _) ?_
  refine denyImp (.head _) ?_
  refine denyImp (A := entry (F+2) 1 0) (B := update mul (F+2) (X+2) 1 0)
    (.tail _ (.head _)) ?_
  refine sub (.tail _ (.tail _ (.head _))) (.head _) (.tail _ (.head _)) ?_
  exact fun {_} h => .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (List.mem_map_of_mem (f := Pattern.lift) (List.mem_map_of_mem (f := Pattern.lift) h)))))))

namespace Growth

theorem two (g : Growth m Γ f F r j z) (lift : ∀ {A : Pattern}, A ∈ Γ → A.lift.lift ∈ Ω) :
    Growth (m+2) Ω (f+2) (F+2) (r+2) (j+2) (z+2) :=
  ⟨Nat.add_lt_add_right g.hf 2,Nat.add_lt_add_right g.hF 2,Nat.add_lt_add_right g.hr 2,
    Nat.add_lt_add_right g.hj 2,Nat.add_lt_add_right g.hz 2,lift g.add,lift g.point⟩

def transitions (g : Growth m Γ f F r j z) (hx : X < m) (hk : k < m) (hu : u < m)
    (s : successor k j ∈ Γ) (fn : functional f k ∈ Γ)
    (endValue : entry f k u ∈ Γ) (op : operation mul X u z ∈ Γ)
    (next : advances mul f X k ∈ Γ) (bad : (advances mul F X j).neg ∈ Γ) : Derives m Γ := by
  refine challenge bad ?_
  intro Ω mem a no lift
  refine (g.two lift).transition (mul := mul) (i := 1) (v := 0) (X := X+2) (k := k+2)
    (u := u+2) (by omega) (by omega) (by omega) (by omega) (by omega) (lift s) (lift fn)
    (lift endValue) ?_ ?_ mem a no
  · cases mul <;> exact lift op
  · cases mul <;> exact lift next

def finish (g : Growth m Γ f F r j z) (hx : X < m) (hk : k < m) (hu : u < m)
    (s : successor k j ∈ Γ) (cov : coverage f k ∈ Γ) (fn : functional f k ∈ Γ)
    (init : begins mul f X ∈ Γ) (endValue : entry f k u ∈ Γ) (op : operation mul X u z ∈ Γ)
    (next : advances mul f X k ∈ Γ) (bad : (exactTrace mul X j z).neg ∈ Γ) : Derives m Γ := by
  refine .instanceAt (((coverage 0 (j+1)).conj (functional 0 (j+1))).conj (tail mul X j z))
    F g.hF bad ?_
  refine .split ((coverage F j).conj (functional F j))
    ((begins mul F X).conj ((entry F j z).conj (advances mul F X j)))
    (by cases mul <;> exact .head _) ?_ ?_
  · refine .split _ _ (.head _) ?_ ?_
    · exact (((g.under _).under _).under _).covered
        (.tail _ (.tail _ (.tail _ (s)))) (.tail _ (.tail _ (.tail _ (cov)))) (.head _)
    · exact (((g.under _).under _).under _).function
        (.tail _ (.tail _ (.tail _ (s)))) (.tail _ (.tail _ (.tail _ (cov)))) (.tail _ (.tail _ (.tail _ (fn)))) (.head _)
  · refine .split _ _ (.head _) ?_ ?_
    · exact (((g.under _).under _).under _).beginsAgain (.tail _ (.tail _ (.tail _ (init)))) (.head _)
    · refine .split _ _ (.head _) ?_ ?_
      · exact weaken g.last.proof (keep (fun _ e => .tail _ (.tail _ (.tail _ (e)))) _)
      · exact ((((g.under _).under _).under _).under _).transitions hx hk hu
          (.tail _ (.tail _ (.tail _ (.tail _ (s)))))
          (.tail _ (.tail _ (.tail _ (.tail _ (fn)))))
          (.tail _ (.tail _ (.tail _ (.tail _ (endValue)))))
          (.tail _ (.tail _ (.tail _ (.tail _ (op)))))
          (.tail _ (.tail _ (.tail _ (.tail _ (next))))) (.head _)

end Growth
end Insert
end Decode
end Trace
end Graph

end Evaluation

end Script.Counter
end TimeTravelZF.Aux.Replay.Numeric.Internal
