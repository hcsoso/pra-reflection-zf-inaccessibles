import TimeTravelZF.CounterInsert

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

def pointwise (hi : i < m) (hf : f < m) (hr : r < m) (hu : u < m) (hl : l < m)
    (s : pair u r r ∈ Γ) (t : pair l f u ∈ Γ) (e : unionOf F l ∈ Γ)
    (bad : (iffP (.mem i F) (option i f r)).neg ∈ Γ) : Derives m Γ := by
  refine allAt (A := iffP (.mem 0 (F+1)) (through 0 (l+1))) hi e ?_
  refine .unpack (implies (.mem i F) (through i l)) (implies (through i l) (.mem i F)) (.head _) ?_
  refine .split (implies (.mem i F) (option i f r)) (implies (option i f r) (.mem i F))
    (.tail _ (.tail _ (.tail _ bad))) ?_ ?_
  · refine denyImp (.head _) ?_
    refine mp (A := .mem i F) (B := through i l) (.tail _ (.tail _ (.tail _ (.head _)))) (.head _) ?_
    exact fromThrough hi hf hr hu hl
      (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (s)))))))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (t))))))))
      (.head _) (.tail _ (.tail _ (.head _)))
  · refine denyImp (.head _) ?_
    refine .split (through i l) (Pattern.mem i F).neg
      (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) ?_ ?_
    · exact buildThrough hi hf hr hu hl
        (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (s)))))))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (t))))))))
        (.tail _ (.head _)) (.head _)
    · exact .clash _ (.tail _ (.tail _ (.head _))) (.head _)

def computed (hf : f < m) (hr : r < m) (hu : u < m) (hl : l < m)
    (s : pair u r r ∈ Γ) (t : pair l f u ∈ Γ) (e : unionOf F l ∈ Γ)
    (bad : (adjoin f r F).neg ∈ Γ) : Derives m Γ := by
  refine counterexample (A := iffP (.mem 0 (F+1)) (option 0 (f+1) (r+1))) bad ?_
  exact pointwise (i := 0) (f := f+1) (r := r+1) (u := u+1) (l := l+1) (F := F+1)
    (by omega) (by omega) (by omega) (by omega) (by omega)
    (.tail _ (List.mem_map_of_mem (f := Pattern.lift) s))
    (.tail _ (List.mem_map_of_mem (f := Pattern.lift) t))
    (.tail _ (List.mem_map_of_mem (f := Pattern.lift) e)) (.head _)

theorem adjoinWidth (f r F : Nat) :
    (adjoin f r F).width = max (F+1) (max (f+1) (r+1)) := by
  simp only [adjoin,every,iffP,implies,option,Pattern.width]
  omega

/-- The new set is the union of the unordered pair of f and the singleton of r. -/
def existsAdjoin (hf : f < m) (hr : r < m) : Fact m Γ (adjoin (f+1) (r+1) 0).ex := by
  refine ⟨by rw [Pattern.width,adjoinWidth]; omega, ?_⟩
  refine withPair hr hr ?_
  refine withPair (i := f+1) (j := 0) (by omega) (by omega) ?_
  refine unionWitness (l := 0) (by omega) ?_
  refine .instanceAt (adjoin (f+4) (r+4) 0) 0 (by omega)
    (.tail _ (.tail _ (.tail _ (.head _)))) ?_
  exact computed (f := f+3) (r := r+3) (u := 2) (l := 1) (F := 0)
    (by omega) (by omega) (by omega) (by omega)
    (.tail _ (.tail _ (.tail _ (.head _)))) (.tail _ (.tail _ (.head _))) (.tail _ (.head _)) (.head _)

def withAdjoin (hf : f < m) (hr : r < m)
    (sub : Derives (m+1) (adjoin (f+1) (r+1) 0 :: Γ.map Pattern.lift)) : Derives m Γ :=
  (existsAdjoin hf hr).use (.witness _ (.head _) (weaken sub (keep (fun _ e => .tail _ e) _)))

def unpackNew (hi : i < m) (h : adjoin f r F ∈ Γ) (a : Pattern.mem i F ∈ Γ)
    (old : Derives m (.mem i f :: Γ)) (new : Derives m (.eq i r :: Γ)) : Derives m Γ := by
  refine allAt (A := iffP (.mem 0 (F+1)) (option 0 (f+1) (r+1))) hi h ?_
  refine .unpack (implies (.mem i F) (option i f r)) (implies (option i f r) (.mem i F)) (.head _) ?_
  refine mp (A := .mem i F) (B := option i f r) (.head _) (.tail _ (.tail _ (.tail _ a))) ?_
  refine ifEither (.head _) (weaken old (keep ?_ _)) (weaken new (keep ?_ _))
  all_goals exact fun _ e => .tail _ (.tail _ (.tail _ (.tail _ e)))

def retain (hi : i < m) (hF : F < m) (h : adjoin f r F ∈ Γ) (a : Pattern.mem i f ∈ Γ) :
    Fact m Γ (.mem i F) := by
  refine ⟨by simp only [Pattern.width]; omega,?_⟩
  refine allAt (A := iffP (.mem 0 (F+1)) (option 0 (f+1) (r+1))) hi (.tail _ h) ?_
  refine .unpack (implies (.mem i F) (option i f r)) (implies (option i f r) (.mem i F)) (.head _) ?_
  refine .split (option i f r) (Pattern.mem i F).neg (.tail _ (.head _)) ?_ ?_
  · refine .doubleNeg ((Pattern.mem i f).neg.conj (Pattern.eq i r).neg) (.head _) ?_
    refine .unpack _ _ (.head _) ?_
    exact .clash _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (a))))))))) (.head _)
  · exact .clash _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.head _)

def inserted (hr : r < m) (hF : F < m) (h : adjoin f r F ∈ Γ) : Fact m Γ (.mem r F) := by
  refine ⟨by simp only [Pattern.width]; omega,?_⟩
  refine allAt (A := iffP (.mem 0 (F+1)) (option 0 (f+1) (r+1))) hr (.tail _ h) ?_
  refine .unpack (implies (.mem r F) (option r f r)) (implies (option r f r) (.mem r F)) (.head _) ?_
  refine .split (option r f r) (Pattern.mem r F).neg (.tail _ (.head _)) ?_ ?_
  · refine .doubleNeg ((Pattern.mem r f).neg.conj (Pattern.eq r r).neg) (.head _) ?_
    exact .unpack _ _ (.head _) (.refl r (.tail _ (.head _)))
  · exact .clash _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.head _)

end Insert
end Decode
end Trace
end Graph

end Evaluation

end Script.Counter
end TimeTravelZF.Aux.Replay.Numeric.Internal
