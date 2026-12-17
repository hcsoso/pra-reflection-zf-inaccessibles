import TimeTravelZF.CounterMakePair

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

def indexSelf (hi : i < m) : Fact m Γ (index i i) := by
  refine ⟨by simp only [index,Pattern.width]; omega, ?_⟩
  refine .doubleNeg ((Pattern.mem i i).neg.conj (Pattern.eq i i).neg) (.head _) ?_
  exact .unpack _ _ (.head _) (.refl i (.tail _ (.head _)))

def emptyIndex (hi : i < m) (hj : j < m) (h : index i j ∈ Γ)
    (e : Extension.empty j ∈ Γ) : Fact m Γ (.eq i j) := by
  refine ⟨by simp only [Pattern.width]; omega, ?_⟩
  refine .split (Pattern.mem i j).neg (Pattern.eq i j).neg (.tail _ h) ?_ ?_
  · refine .doubleNeg (.mem i j) (.head _) ?_
    refine allAt (A := (Pattern.mem 0 (j+1)).neg) hi (.tail _ (.tail _ (.tail _ e))) ?_
    exact .clash (.mem i j) (.tail _ (.head _)) (.head _)
  · exact .clash _ (.tail _ (.head _)) (.head _)

def moveIndex (hf : f < m) (hv : v < m) (e : Fact m Γ (.eq i j)) (a : Fact m Γ (entry f i v)) :
    Fact m Γ (entry f j v) := by
  have h := e.fit
  simp only [Pattern.width] at h
  refine ⟨by rw [entryWidth]; omega, Fact.combine (e.under _) (a.under _) ?_⟩
  exact .replace i j (entry (f+1) 0 (v+1)) (by rw [entryWidth]; omega)
    (.tail _ (.head _)) (.head _) (.tail _ (.tail _ (.head _)))

def described (r y : Nat) := ((index 1 (y+2)).conj (ordered 1 0 (r+2))).ex.ex

def describe (hi : i < m) (hv : v < m) (a : Fact m Γ (index i j)) (p : Fact m Γ (ordered i v r))
    (bad : (described r j).neg ∈ Γ) : Derives m Γ := by
  refine .instanceAt ((index 1 (j+2)).conj (ordered 1 0 (r+2))).ex i hi bad ?_
  refine .instanceAt ((index (i+1) (j+1)).conj (ordered (i+1) 0 (r+1))) v hv (.head _) ?_
  refine .split (index i j) (ordered i v r) (.head _) ?_ ?_
  · exact weaken a.proof (keep (fun _ h => .tail _ (.tail _ h)) _)
  · exact weaken p.proof (keep (fun _ h => .tail _ (.tail _ h)) _)

def coverSingle (hi : i < m) (hv : v < m) (hr : r < m) (hf : f < m)
    (s : pair f r r ∈ Γ) (p : ordered i v r ∈ Γ) (bad : (coverage f i).neg ∈ Γ) : Derives m Γ := by
  refine counterexample (A := implies (.mem 0 (f+1)) (described 0 (i+1))) bad ?_
  refine denyImp (.head _) ?_
  have z := List.mem_map_of_mem (f := Pattern.lift) s
  have w := List.mem_map_of_mem (f := Pattern.lift) p
  refine describe (i := i+1) (v := v+1) (by omega) (by omega) (indexSelf (by omega)) ?_
    (.tail _ (.head _))
  refine movePair (r := r+1) (by omega) (by omega) ?_ (.tail _ (.tail _ (.tail _ w)))
  exact (singleton (u := f+1) (by omega) (.tail _ (.tail _ (.tail _ z)))
    (Fact.known (by simp only [Pattern.width]; omega) (.head _))).symm

/-- Any entry of the singleton graph has the stored second coordinate,
even before the index has been identified. -/
def onlyValue (hi : i < m) (hv : v < m) (hr : r < m) (hf : f < m)
    (hj : j < m) (hz : z < m) (s : pair f r r ∈ Γ) (p : ordered i v r ∈ Γ)
    (a : entry f j z ∈ Γ) : Fact m Γ (.eq z v) := by
  refine ⟨by simp only [Pattern.width]; omega, ?_⟩
  refine .witness ((Pattern.mem 0 (f+1)).conj (ordered (j+1) (z+1) 0)) (.tail _ a) ?_
  refine .unpack (.mem 0 (f+1)) (ordered (j+1) (z+1) 0) (.head _) ?_
  refine Fact.use (A := ordered (i+1) (v+1) 0) ?_ ?_
  · refine movePair (r := r+1) (by omega) (by omega) ?_ (.tail _ (.tail _ (.tail _ (.tail _
      (List.mem_map_of_mem (f := Pattern.lift) p)))))
    exact (singleton (u := f+1) (by omega) (.tail _ (.tail _ (.tail _ (.tail _
      (List.mem_map_of_mem (f := Pattern.lift) s)))))
      (Fact.known (by simp only [Pattern.width]; omega) (.head _))).symm
  · refine Fact.use (A := .eq (z+1) (v+1)) ?_ ?_
    · exact coordinate (i := j+1) (v := z+1) (j := i+1) (z := v+1) (f := 0)
        true (by omega) (by omega) (by omega) (by omega) (by omega)
        (.tail _ (.tail _ (.head _))) (.head _)
    · exact .clash _ (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))

def singleGraph (hi : i < m) (hv : v < m) (hr : r < m) (hf : f < m)
    (s : pair f r r ∈ Γ) (p : ordered i v r ∈ Γ) (e : Extension.empty i ∈ Γ)
    (bad : (functional f i).neg ∈ Γ) : Derives m Γ := by
  refine counterexample (A := implies (index 0 (i+1)) (assigned (f+1) 0)) bad ?_
  refine denyImp (.head _) ?_
  refine .instanceAt ((entry (f+2) 1 0).conj (unique (f+2) 1 0)) (v+1) (by omega)
    (.tail _ (.head _)) ?_
  refine .split (entry (f+1) 0 (v+1)) (unique (f+1) 0 (v+1)) (.head _) ?_ ?_
  · refine Fact.use (A := entry (f+1) 0 (v+1)) ?_ (.clash _ (.head _) (.tail _ (.head _)))
    refine moveIndex (i := i+1) (by omega) (by omega) ?_ ?_
    · exact (emptyIndex (by omega) (by omega) (.tail _ (.tail _ (.head _)))
        (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (List.mem_map_of_mem (f := Pattern.lift) e))))))).symm
    · exact makeEntry (r := r+1) (by omega) (by omega) (by omega) (by omega)
        (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (List.mem_map_of_mem (f := Pattern.lift) p))))))
        (first (j := r+1) (by omega) (by omega)
          (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (List.mem_map_of_mem (f := Pattern.lift) s)))))))
  · refine counterexample (A := implies (entry (f+2) 1 0) (.eq 0 (v+2))) (.head _) ?_
    refine denyImp (.head _) ?_
    refine Fact.use (A := .eq 0 (v+2)) ?_ (.clash _ (.head _) (.tail _ (.tail _ (.head _))))
    exact onlyValue (i := i+2) (r := r+2) (f := f+2) (j := 1)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (List.mem_map_of_mem (f := Pattern.lift) (List.mem_map_of_mem (f := Pattern.lift) s))))))))))
      (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (List.mem_map_of_mem (f := Pattern.lift) (List.mem_map_of_mem (f := Pattern.lift) p)))))))))) (.head _)

end Decode
end Trace
end Graph

end Evaluation

end Script.Counter
end TimeTravelZF.Aux.Replay.Numeric.Internal
