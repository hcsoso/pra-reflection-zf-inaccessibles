import TimeTravelZF.CounterGrowth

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

variable {Y : Nat}

def readCovered (hi : i < m) (cov : coverage f k ∈ Γ) (a : Pattern.mem i f ∈ Γ)
    (sub : ∀ {Ω : List Pattern}, index 1 (k+2) ∈ Ω → ordered 1 0 (i+2) ∈ Ω →
      (∀ {A : Pattern}, A ∈ Γ → A.lift.lift ∈ Ω) → Derives (m+2) Ω) :
    Derives m Γ := by
  refine allAt (A := implies (.mem 0 (f+1)) (described 0 (k+1))) hi cov ?_
  refine mp (A := .mem i f) (B := described i k) (.head _) (.tail _ a) ?_
  refine .witness _ (.head _) (.witness _ (.head _) ?_)
  refine .unpack (index 1 (k+2)) (ordered 1 0 (i+2)) (.head _) ?_
  refine sub (.head _) (.tail _ (.head _)) ?_
  exact fun {_} e => .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (List.mem_map_of_mem (f := Pattern.lift) (List.mem_map_of_mem (f := Pattern.lift) e)))))))

def below (hi : i < m) (hY : Y < m) (s : successor k Y ∈ Γ) (idx : index i k ∈ Γ) :
    Fact m Γ (.mem i Y) :=
  ⟨by simp only [Pattern.width]; omega,
    insideSucc hi (.tail _ s) (.tail _ idx) (.head _)⟩

def asIndex (hi : i < m) (hY : Y < m) (a : Fact m Γ (.mem i Y)) :
    Fact m Γ (index i Y) :=
  ⟨by simp only [index,Pattern.width]; omega,
    (a.under _).use (indexFrom (.head _) (.tail _ (.head _)))⟩

/-- Every old entry has an index strictly below the added one.
Coverage gives some ordered representation. Decoding recovers the
actual index of the entry under consideration. -/
def oldBelow (hi : i < m) (hv : v < m) (hY : Y < m) (s : successor k Y ∈ Γ)
    (cov : coverage f k ∈ Γ) (a : entry f i v ∈ Γ) :
    Fact m Γ (.mem i Y) := by
  refine ⟨by simp only [Pattern.width]; omega,openEntry (.tail _ a) ?_⟩
  intro Ω mem p lift
  refine readCovered (k := k+1) (Nat.zero_lt_succ m) (lift (.tail _ cov)) mem ?_
  intro Λ idx code more
  have h := coordinate (m := m+3) (i := i+3) (v := v+3) (j := 1) (z := 0) (f := 2)
    false (by omega) (by omega) (by omega) (by omega) (by omega) (more p) code
  have b := below (Y := Y+3) (k := k+3) (i := 1) (m := m+3)
    (by omega) (by omega) (more (lift (.tail _ s))) idx
  exact (pick (i := i+3) (by omega) h b).use
    (.clash _ (.head _) (.tail _ (more (lift (.head _)))))

def separate (hi : i < m) (hY : Y < m) (mem : Fact m Γ (.mem i Y))
    (eq : Pattern.eq i Y ∈ Γ) : Derives m Γ :=
  mem.use (weaken (Strict.Cycle.forward hi hY) (by simp [List.cons_subset,eq]))

namespace Growth

def covered (g : Growth m Γ f F r j z) (s : successor k j ∈ Γ)
    (cov : coverage f k ∈ Γ) (bad : (coverage F j).neg ∈ Γ) : Derives m Γ := by
  refine counterexample (A := implies (.mem 0 (F+1)) (described 0 (j+1))) bad ?_
  refine denyImp (.head _) ?_
  have hj := g.hj
  have hz := g.hz
  have lift : ∀ {A : Pattern}, A ∈ Γ →
      A.lift ∈ (Pattern.mem 0 (F+1) :: (described 0 (j+1)).neg ::
        (implies (.mem 0 (F+1)) (described 0 (j+1))).neg :: Γ.map Pattern.lift) :=
    fun {_} h => .tail _ (.tail _ (.tail _ (List.mem_map_of_mem h)))
  have u := g.more lift
  refine unpackNew (Nat.zero_lt_succ m) u.add (.head _) ?_ ?_
  · refine readCovered (k := k+1) (Nat.zero_lt_succ m) (.tail _ (lift cov)) (.head _) ?_
    intro Ω idx code more
    have h := below (m := m+3) (i := 1) (k := k+3) (Y := j+3)
      (by omega) (by omega) (more (.tail _ (lift s))) idx
    refine describe (i := 1) (v := 0) (r := 2) (j := j+3)
      (by omega) (by omega) (asIndex (by omega) (by omega) h)
      (Fact.known (by rw [orderedWidth]; omega) code) ?_
    exact more (.tail _ (.tail _ (.head _)))
  · refine describe (i := j+1) (v := z+1) (r := 0) (j := j+1)
      u.hj u.hz (indexSelf u.hj) ?_ (.tail _ (.tail _ (.head _)))
    exact movePair u.hj u.hz (Fact.equal (Nat.zero_lt_succ m) u.hr (.head _)).symm (.tail _ u.point)

end Growth
end Insert
end Decode
end Trace
end Graph

end Evaluation

end Script.Counter
end TimeTravelZF.Aux.Replay.Numeric.Internal
