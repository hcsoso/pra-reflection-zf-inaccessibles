import TimeTravelZF.CounterTraceDescent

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

/-- A derived formula together with the bound required to cut on it. -/
structure Fact (m : Nat) (Γ : List Pattern) (A : Pattern) where
  fit : A.width ≤ m
  proof : Derives m (A.neg :: Γ)

namespace Fact

def use (a : Fact m Γ A) (t : Derives m (A :: Γ)) : Derives m Γ :=
  .cut A a.fit t a.proof

def under (a : Fact m Γ A) (B : Pattern) : Fact m (B :: Γ) A :=
  ⟨a.fit,weaken a.proof (keep (fun _ h => .tail _ h) _)⟩

def known (fit : A.width ≤ m) (h : A ∈ Γ) : Fact m Γ A :=
  ⟨fit,.clash _ (.tail _ h) (.head _)⟩

def combine (a : Fact m Γ A) (b : Fact m Γ B)
    (t : Derives m (B :: A :: Γ)) : Derives m Γ :=
  a.use ((b.under _).use t)

def refl (hi : i < m) : Fact m Γ (.eq i i) :=
  ⟨by simp only [Pattern.width]; omega,.refl i (.head _)⟩

def equal (hi : i < m) (hj : j < m) (h : Pattern.eq i j ∈ Γ) : Fact m Γ (.eq i j) :=
  known (by simp only [Pattern.width]; omega) h

def symm (e : Fact m Γ (.eq i j)) : Fact m Γ (.eq j i) := by
  have h := e.fit
  simp only [Pattern.width] at h
  refine ⟨by simp only [Pattern.width]; omega, ?_⟩
  refine combine (e.under _) ((refl (i := i) (by omega)).under _) ?_
  exact .replace i j (.eq 0 (i+1)) (by simp only [Pattern.width]; omega)
    (.tail _ (.head _)) (.head _) (.tail _ (.tail _ (.head _)))

def trans (a : Fact m Γ (.eq i j)) (b : Fact m Γ (.eq j k)) : Fact m Γ (.eq i k) := by
  have h := a.fit
  have g := b.fit
  simp only [Pattern.width] at h g
  refine ⟨by simp only [Pattern.width]; omega, ?_⟩
  refine combine (a.under _) (b.under _) ?_
  exact .replace j k (.eq (i+1) 0) (by simp only [Pattern.width]; omega)
    (.head _) (.tail _ (.head _)) (.tail _ (.tail _ (.head _)))

def target (a : Fact m Γ (.mem i j)) (b : Fact m Γ (.eq j k)) : Fact m Γ (.mem i k) := by
  have h := a.fit
  have g := b.fit
  simp only [Pattern.width] at h g
  refine ⟨by simp only [Pattern.width]; omega, ?_⟩
  refine combine (a.under _) (b.under _) ?_
  exact .replace j k (.mem (i+1) 0) (by simp only [Pattern.width]; omega)
    (.head _) (.tail _ (.head _)) (.tail _ (.tail _ (.head _)))

end Fact

def first (hu : u < m) (hi : i < m) (p : pair u i j ∈ Γ) : Fact m Γ (.mem i u) := by
  refine ⟨by simp only [Pattern.width]; omega, ?_⟩
  refine allAt (A := spec 0 (u+1) (i+1) (j+1)) hi (.tail _ p) ?_
  refine .unpack (implies (.mem i u) (Strict.Cycle.sides i i j)) (implies (Strict.Cycle.sides i i j) (.mem i u)) (.head _) ?_
  refine .split (Strict.Cycle.sides i i j) (Pattern.mem i u).neg (.tail _ (.head _)) ?_ ?_
  · refine .doubleNeg ((Pattern.eq i i).neg.conj (Pattern.eq i j).neg) (.head _) ?_
    exact .unpack _ _ (.head _) (.refl i (.head _))
  · exact .clash _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.head _)

def second (hu : u < m) (hj : j < m) (p : pair u i j ∈ Γ) : Fact m Γ (.mem j u) := by
  refine ⟨by simp only [Pattern.width]; omega, ?_⟩
  refine allAt (A := spec 0 (u+1) (i+1) (j+1)) hj (.tail _ p) ?_
  refine .unpack (implies (.mem j u) (Strict.Cycle.sides j i j)) (implies (Strict.Cycle.sides j i j) (.mem j u)) (.head _) ?_
  refine .split (Strict.Cycle.sides j i j) (Pattern.mem j u).neg (.tail _ (.head _)) ?_ ?_
  · refine .doubleNeg ((Pattern.eq j i).neg.conj (Pattern.eq j j).neg) (.head _) ?_
    exact .unpack _ _ (.head _) (.refl j (.tail _ (.head _)))
  · exact .clash _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.head _)

/-- Only the two equality branches are exposed to the caller. -/
def casesPair (p : pair u i j ∈ Γ) (mem : Fact m Γ (.mem v u))
    (yes : Derives m (.eq v i :: Γ)) (no : Derives m (.eq v j :: Γ)) : Derives m Γ := by
  have h := mem.fit
  simp only [Pattern.width] at h
  refine mem.use ?_
  refine allAt (u := v) (A := spec 0 (u+1) (i+1) (j+1)) (by omega) (.tail _ p) ?_
  refine .unpack (implies (.mem v u) (Strict.Cycle.sides v i j)) (implies (Strict.Cycle.sides v i j) (.mem v u)) (.head _) ?_
  refine mp (A := .mem v u) (B := Strict.Cycle.sides v i j) (.head _) (.tail _ (.tail _ (.tail _ (.head _)))) ?_
  refine .split (Pattern.eq v i).neg (Pattern.eq v j).neg (.head _) ?_ ?_
  · refine .doubleNeg (.eq v i) (.head _) (weaken yes (keep ?_ _))
    exact fun _ e => .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (e))))))
  · refine .doubleNeg (.eq v j) (.head _) (weaken no (keep ?_ _))
    exact fun _ e => .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (e))))))

def singleton (hi : i < m) (p : pair u i i ∈ Γ) (mem : Fact m Γ (.mem v u)) :
    Fact m Γ (.eq v i) := by
  have h := mem.fit
  simp only [Pattern.width] at h
  refine ⟨by simp only [Pattern.width]; omega, casesPair (.tail _ p) (mem.under _) ?_ ?_⟩
  all_goals exact .clash _ (.head _) (.tail _ (.head _))

end Decode
end Trace
end Graph

end Evaluation

end Script.Counter
end TimeTravelZF.Aux.Replay.Numeric.Internal
