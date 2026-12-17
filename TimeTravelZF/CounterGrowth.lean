import TimeTravelZF.CounterAdjoin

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

def openEntry (a : entry f i v ∈ Γ)
    (sub : ∀ {Ω : List Pattern}, Pattern.mem 0 (f+1) ∈ Ω → ordered (i+1) (v+1) 0 ∈ Ω →
      (∀ {A : Pattern}, A ∈ Γ → A.lift ∈ Ω) → Derives (m+1) Ω) : Derives m Γ := by
  refine .witness _ a ?_
  refine .unpack (.mem 0 (f+1)) (ordered (i+1) (v+1) 0) (.head _) ?_
  refine sub (.head _) (.tail _ (.head _)) ?_
  exact fun {_} e => .tail _ (.tail _ (.tail _ (List.mem_map_of_mem e)))

structure Growth (m : Nat) (Γ : List Pattern) (f F r j z : Nat) : Prop where
  hf : f < m
  hF : F < m
  hr : r < m
  hj : j < m
  hz : z < m
  add : adjoin f r F ∈ Γ
  point : ordered j z r ∈ Γ

namespace Growth

theorem under (g : Growth m Γ f F r j z) (A : Pattern) : Growth m (A :: Γ) f F r j z :=
  ⟨g.hf,g.hF,g.hr,g.hj,g.hz,.tail _ g.add,.tail _ g.point⟩

theorem more (g : Growth m Γ f F r j z) (h : ∀ {A : Pattern}, A ∈ Γ → A.lift ∈ Ω) :
    Growth (m+1) Ω (f+1) (F+1) (r+1) (j+1) (z+1) :=
  ⟨Nat.succ_lt_succ g.hf,Nat.succ_lt_succ g.hF,Nat.succ_lt_succ g.hr,Nat.succ_lt_succ g.hj,
    Nat.succ_lt_succ g.hz,h g.add,h g.point⟩

def last (g : Growth m Γ f F r j z) : Fact m Γ (entry F j z) :=
  makeEntry g.hF g.hj g.hz g.hr g.point (inserted g.hr g.hF g.add)

def carry (g : Growth m Γ f F r j z) (hi : i < m) (hv : v < m) (a : entry f i v ∈ Γ) :
    Fact m Γ (entry F i v) := by
  have hF := g.hF
  refine ⟨by rw [entryWidth]; omega,openEntry (.tail _ a) ?_⟩
  intro Ω mem p lift
  have k := (g.under _).more lift
  have t := makeEntry k.hF (Nat.succ_lt_succ hi) (Nat.succ_lt_succ hv)
    (Nat.zero_lt_succ m) p (retain (Nat.zero_lt_succ m) k.hF k.add mem)
  exact t.use (.clash _ (.head _) (.tail _ (lift (.head _))))

def decodeNew (g : Growth m Γ f F r j z) (hi : i < m) (hv : v < m)
    (a : entry F i v ∈ Γ) (no : (entry f i v).neg ∈ Γ) (secondSlot : Bool) :
    Fact m Γ (if secondSlot then .eq v z else .eq i j) := by
  have hj := g.hj
  have hz := g.hz
  refine ⟨by cases secondSlot <;> simp only [Bool.false_eq_true,↓reduceIte,Pattern.width] <;> omega,
    openEntry (.tail _ a) ?_⟩
  intro Ω mem p lift
  have k := (g.under _).more lift
  have zero := Nat.zero_lt_succ m
  refine unpackNew zero k.add mem ?_ ?_
  · have t := makeEntry k.hf (Nat.succ_lt_succ hi) (Nat.succ_lt_succ hv) zero
      (.tail _ p) (Fact.known (by have := k.hf; simp only [Pattern.width]; omega) (.head _))
    exact t.use (.clash _ (.head _) (.tail _ (.tail _ (lift (.tail _ no)))))
  · have t := movePair k.hj k.hz (Fact.equal zero k.hr (Γ := Pattern.eq 0 (r+1) :: Ω)
      (.head _)).symm (.tail _ k.point)
    refine t.use ?_
    have eq := coordinate secondSlot (Nat.succ_lt_succ hi) (Nat.succ_lt_succ hv)
      k.hj k.hz zero (.tail _ (.tail (.eq 0 (r+1)) p)) (.head _)
    refine eq.use (.clash _ (.head _) ?_)
    cases secondSlot <;> exact .tail _ (.tail _ (.tail _ (lift (.head _))))

def casesEntry (g : Growth m Γ f F r j z) (hi : i < m) (hv : v < m)
    (a : entry F i v ∈ Γ) (old : Derives m (entry f i v :: Γ))
    (new : Derives m (.eq v z :: .eq i j :: Γ)) : Derives m Γ := by
  have hf := g.hf
  refine .cut (entry f i v) (by rw [entryWidth]; omega) old ?_
  refine Fact.combine ((g.under _).decodeNew hi hv (.tail _ a) (.head _) false)
    ((g.under _).decodeNew hi hv (.tail _ a) (.head _) true) ?_
  exact weaken new (keep (keep (fun _ e => .tail _ e) _) _)

end Growth
end Insert
end Decode
end Trace
end Graph

end Evaluation

end Script.Counter
end TimeTravelZF.Aux.Replay.Numeric.Internal
