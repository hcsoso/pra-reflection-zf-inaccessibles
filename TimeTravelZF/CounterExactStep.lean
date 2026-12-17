import TimeTravelZF.CounterAdvanceGraph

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

def extendGraph (hx : X < m) (hk : k < m) (hu : u < m) (hj : j < m) (hz : z < m) (hf : f < m)
    (s : successor k j ∈ Γ) (cov : coverage f k ∈ Γ) (fn : functional f k ∈ Γ)
    (init : begins mul f X ∈ Γ) (endValue : entry f k u ∈ Γ) (op : operation mul X u z ∈ Γ)
    (next : advances mul f X k ∈ Γ) (bad : (exactTrace mul X j z).neg ∈ Γ) : Derives m Γ := by
  refine withOrdered hj hz ?_
  refine withAdjoin (f := f+1) (r := 0) (by omega) (by omega) ?_
  let Ω := adjoin (f+2) 1 0 :: (ordered (j+1) (z+1) 0 :: Γ.map Pattern.lift).map Pattern.lift
  have lift : ∀ {A : Pattern}, A ∈ Γ → A.lift.lift ∈ Ω :=
    fun {_} h => .tail _ (.tail _ (List.mem_map_of_mem (f := Pattern.lift)
      (List.mem_map_of_mem (f := Pattern.lift) h)))
  have g : Growth (m+2) Ω (f+2) 0 1 (j+2) (z+2) :=
    ⟨by omega,by omega,by omega,by omega,by omega,.head _,.tail _ (.head _)⟩
  refine g.finish (mul := mul) (X := X+2) (k := k+2) (u := u+2)
    (by omega) (by omega) (by omega) (lift s) (lift cov) (lift fn) ?_ (lift endValue) ?_ ?_ ?_
  · cases mul <;> exact lift init
  · cases mul <;> exact lift op
  · cases mul <;> exact lift next
  · cases mul <;> exact lift bad

def openTrace (old : exactTrace mul X k u ∈ Γ)
    (sub : ∀ {Ω : List Pattern}, coverage 0 (k+1) ∈ Ω → functional 0 (k+1) ∈ Ω →
      begins mul 0 (X+1) ∈ Ω → entry 0 (k+1) (u+1) ∈ Ω → advances mul 0 (X+1) (k+1) ∈ Ω →
      (∀ {A : Pattern}, A ∈ Γ → A.lift ∈ Ω) → Derives (m+1) Ω) : Derives m Γ := by
  refine .witness _ old ?_
  refine .unpack ((coverage 0 (k+1)).conj (functional 0 (k+1))) (tail mul X k u) (.head _) ?_
  refine .unpack (coverage 0 (k+1)) (functional 0 (k+1)) (.head _) ?_
  refine .unpack (base mul X) ((entry 0 (k+1) (u+1)).conj (advance mul X k))
    (.tail _ (.tail _ (.tail _ (.head _)))) ?_
  refine .unpack (entry 0 (k+1) (u+1)) (advance mul X k) (.tail _ (.head _)) ?_
  refine sub (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.tail _ (.tail _ (.head _))) (.head _) (.tail _ (.head _)) ?_
  exact fun {_} h => .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (List.mem_map_of_mem (f := Pattern.lift) h)))))))))

/-- Extend an exact trace at y by the new transition v ↦ z.
Only the old graph, the successor relation and that transition are used. -/
def extendTrace (hx : X < m) (hk : k < m) (hu : u < m) (hj : j < m) (hz : z < m)
    (old : exactTrace mul X k u ∈ Γ) (s : successor k j ∈ Γ) (op : operation mul X u z ∈ Γ)
    (bad : (exactTrace mul X j z).neg ∈ Γ) : Derives m Γ := by
  refine openTrace old ?_
  intro Ω cov fn init last next lift
  refine extendGraph (mul := mul) (X := X+1) (k := k+1) (u := u+1) (j := j+1) (z := z+1)
    (f := 0) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (lift s) cov fn init last ?_ next ?_
  · cases mul <;> exact lift op
  · cases mul <;> exact lift bad

/-- In order of slots v,z,Y,y,x the operation is S(v,z) for addition
and Add(v,x,z) for multiplication. -/
def exactStep (mul : Bool) :
    Derives 5 [exactTrace mul 4 3 0,successor 3 2,operation mul 4 0 1,(exactTrace mul 4 2 1).neg] :=
  extendTrace (X := 4) (k := 3) (u := 0) (j := 2) (z := 1) (mul := mul)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (.head _) (.tail _ (.head _)) (.tail _ (.tail _ (.head _))) (.tail _ (.tail _ (.tail _ (.head _))))

end Insert
end Decode
end Trace
end Graph

end Evaluation

end Script.Counter
end TimeTravelZF.Aux.Replay.Numeric.Internal
