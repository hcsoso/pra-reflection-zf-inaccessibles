import TimeTravelZF.CounterPairFacts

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

/-- The three unordered pairs in the Kuratowski definition. -/
structure Parts (m : Nat) (Γ : List Pattern) (f i v r l : Nat) where
  hf : f < m
  hi : i < m
  hv : v < m
  hr : r < m
  hl : l < m
  one : pair r i i ∈ Γ
  two : pair l i v ∈ Γ
  outer : pair f r l ∈ Γ

namespace Parts

theorem under (p : Parts m Γ f i v r l) (A : Pattern) : Parts m (A :: Γ) f i v r l :=
  ⟨p.hf,p.hi,p.hv,p.hr,p.hl,.tail _ p.one,.tail _ p.two,.tail _ p.outer⟩

def common (p : Parts m Γ f i v r l) (h : Fact m Γ (.mem u f)) :
    Fact m Γ (.mem i u) := by
  have hi := p.hi
  have hu : u < m := by have a := h.fit; simp only [Pattern.width] at a; omega
  refine ⟨by simp only [Pattern.width]; omega, casesPair (.tail _ p.outer) (h.under _) ?_ ?_⟩
  · have a := first p.hr p.hi p.one
    exact (a.under _).target (Fact.equal hu p.hr (.head _) |>.symm) |>.proof |>
      fun d => weaken d (by simp [List.cons_subset])
  · have a := first p.hl p.hi p.two
    exact (a.under _).target (Fact.equal hu p.hl (.head _) |>.symm) |>.proof |>
      fun d => weaken d (by simp [List.cons_subset])

variable {r' l' : Nat}

def indexEq (p : Parts m Γ f i v r l) (q : Parts m Γ f j z r' l') : Fact m Γ (.eq i j) :=
  singleton q.hi q.one (p.common (first q.hf q.hr q.outer))

def either (p : Parts m Γ f i v r l) (q : Parts m Γ f j z r' l')
    (yes : Derives m (.eq v j :: Γ)) (no : Derives m (.eq v z :: Γ)) : Derives m Γ := by
  have a := second p.hl p.hv p.two
  refine casesPair q.outer (second p.hf p.hl p.outer) ?_ ?_
  · have h := (a.under _).target (Fact.equal p.hl q.hr (.head _))
    exact (singleton q.hi (.tail _ q.one) h).use
      (weaken yes (keep (fun _ e => .tail _ e) _))
  · have h := (a.under _).target (Fact.equal p.hl q.hl (.head _))
    exact casesPair (.tail _ q.two) h
      (weaken yes (keep (fun _ e => .tail _ e) _))
      (weaken no (keep (fun _ e => .tail _ e) _))

def valueEq (p : Parts m Γ f i v r l) (q : Parts m Γ f j z r' l') : Fact m Γ (.eq v z) := by
  have hv := p.hv
  have hz := q.hv
  refine ⟨by simp only [Pattern.width]; omega, (p.under _).either (q.under _) ?_ ?_⟩
  · refine ((q.under _).under _).either ((p.under _).under _) ?_ ?_
    · have a := Fact.equal p.hv q.hi (Γ := Pattern.eq z i :: Pattern.eq v j ::
        (Pattern.eq v z).neg :: Γ) (.tail _ (.head _))
      have b := Fact.equal q.hv p.hi (Γ := Pattern.eq z i :: Pattern.eq v j ::
        (Pattern.eq v z).neg :: Γ) (.head _)
      have c := (((p.indexEq q).under (Pattern.eq v z).neg).under (.eq v j)).under (.eq z i)
      exact ((a.trans c.symm).trans b.symm).use
        (.clash _ (.head _) (.tail _ (.tail _ (.tail _ (.head _)))))
    · exact (Fact.equal q.hv p.hv (.head _)).symm.use
        (.clash _ (.head _) (.tail _ (.tail _ (.tail _ (.head _)))))
  · exact .clash _ (.head _) (.tail _ (.head _))

end Parts

end Decode
end Trace
end Graph

end Evaluation

end Script.Counter
end TimeTravelZF.Aux.Replay.Numeric.Internal
