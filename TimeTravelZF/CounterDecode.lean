import TimeTravelZF.CounterCoordinates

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

def ordered (i v f : Nat) := Pattern.ofZF (ZF.Omega.ordered i v f)

def openOrdered (hi : i < m) (hv : v < m) (hf : f < m) (p : ordered i v f ∈ Γ)
    (sub : ∀ {Ω : List Pattern}, Parts (m+2) Ω (f+2) (i+2) (v+2) 1 0 →
      (∀ {A : Pattern}, A ∈ Γ → A.lift.lift ∈ Ω) → Derives (m+2) Ω) :
    Derives m Γ := by
  refine .witness _ p (.witness _ (.head _) ?_)
  refine .unpack (pair 1 (i+2) (i+2)) ((pair 0 (i+2) (v+2)).conj (pair (f+2) 1 0)) (.head _) ?_
  refine .unpack (pair 0 (i+2) (v+2)) (pair (f+2) 1 0) (.tail _ (.head _)) ?_
  refine sub ⟨by omega,by omega,by omega,by omega,by omega,
      .tail _ (.tail _ (.head _)),.head _,.tail _ (.head _)⟩ ?_
  intro A h
  exact .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ ((List.mem_map_of_mem (List.mem_map_of_mem h))))))))

theorem Parts.raiseTwo (p : Parts m Γ f i v r l)
    (h : ∀ {A : Pattern}, A ∈ Γ → A.lift.lift ∈ Ω) :
    Parts (m+2) Ω (f+2) (i+2) (v+2) (r+2) (l+2) :=
  ⟨Nat.add_lt_add_right p.hf 2,Nat.add_lt_add_right p.hi 2,Nat.add_lt_add_right p.hv 2,
    Nat.add_lt_add_right p.hr 2,Nat.add_lt_add_right p.hl 2,h p.one,h p.two,h p.outer⟩

/-- Read either coordinate of an ordered pair without assuming the
two inner sets are distinct. -/
def coordinate (secondSlot : Bool) (hi : i < m) (hv : v < m) (hj : j < m) (hz : z < m)
    (hf : f < m) (p : ordered i v f ∈ Γ) (q : ordered j z f ∈ Γ) :
    Fact m Γ (if secondSlot then .eq v z else .eq i j) := by
  refine ⟨by cases secondSlot <;> simp only [Bool.false_eq_true,↓reduceIte,Pattern.width] <;> omega,?_⟩
  refine openOrdered hi hv hf (.tail _ p) ?_
  intro Ω a ha
  refine openOrdered (i := j+2) (v := z+2) (f := f+2) (by omega) (by omega) (by omega)
    (ha (.tail _ q)) ?_
  intro Λ b hb
  have left := a.raiseTwo hb
  have no := hb (ha (List.Mem.head _))
  cases secondSlot
  · exact (left.indexEq b).use (.clash _ (.head _) (.tail _ no))
  · exact (left.valueEq b).use (.clash _ (.head _) (.tail _ no))

end Decode
end Trace
end Graph

end Evaluation

end Script.Counter
end TimeTravelZF.Aux.Replay.Numeric.Internal
