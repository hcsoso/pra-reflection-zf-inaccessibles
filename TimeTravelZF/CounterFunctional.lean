import TimeTravelZF.CounterCoverage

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

def proveAssigned (hv : v < m) (a : Fact m Γ (entry F i v))
    (bad : (assigned F i).neg ∈ Γ)
    (sub : ∀ {Ω : List Pattern}, entry (F+1) (i+1) 0 ∈ Ω → (Pattern.eq 0 (v+1)).neg ∈ Ω →
      (∀ {A : Pattern}, A ∈ Γ → A.lift ∈ Ω) → Derives (m+1) Ω) : Derives m Γ := by
  refine .instanceAt ((entry (F+1) (i+1) 0).conj (unique (F+1) (i+1) 0)) v hv bad ?_
  refine .split (entry F i v) (unique F i v) (.head _) ?_ ?_
  · exact weaken a.proof (keep (fun _ h => .tail _ h) _)
  · refine counterexample (A := implies (entry (F+1) (i+1) 0) (.eq 0 (v+1))) (.head _) ?_
    refine denyImp (.head _) ?_
    refine sub (.head _) (.tail _ (.head _)) ?_
    exact fun {_} h => .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (List.mem_map_of_mem (f := Pattern.lift) h)))))

def readOld (hi : i < m) (s : successor k j ∈ Γ) (h : functional f k ∈ Γ)
    (a : Pattern.mem i j ∈ Γ)
    (sub : ∀ {Ω : List Pattern}, entry (f+1) (i+1) 0 ∈ Ω → unique (f+1) (i+1) 0 ∈ Ω →
      (∀ {A : Pattern}, A ∈ Γ → A.lift ∈ Ω) → Derives (m+1) Ω) : Derives m Γ := by
  refine allAt (A := Extension.law (k+1) (j+1)) hi s ?_
  refine .unpack (implies (.mem i j) (index i k)) (implies (index i k) (.mem i j)) (.head _) ?_
  refine mp (A := .mem i j) (B := index i k) (.head _) (.tail _ (.tail _ (.tail _ a))) ?_
  refine allAt (A := implies (index 0 (k+1)) (assigned (f+1) 0)) hi
    (.tail _ (.tail _ (.tail _ (.tail _ h)))) ?_
  refine mp (A := index i k) (B := assigned f i) (.head _) (.tail _ (.head _)) ?_
  refine .witness ((entry (f+1) (i+1) 0).conj (unique (f+1) (i+1) 0)) (.head _) ?_
  refine .unpack _ _ (.head _) ?_
  refine sub (.head _) (.tail _ (.head _)) ?_
  exact fun {_} h => .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (List.mem_map_of_mem (f := Pattern.lift) h)))))))))

namespace Growth

def oldAssigned (g : Growth m Γ f F r j z) (hi : i < m)
    (s : successor k j ∈ Γ) (fn : functional f k ∈ Γ) (a : Pattern.mem i j ∈ Γ)
    (bad : (assigned F i).neg ∈ Γ) : Derives m Γ := by
  refine readOld hi s fn a ?_
  intro Ω ent uniq lift
  have t := g.more lift
  refine proveAssigned (Nat.zero_lt_succ m) (t.carry (Nat.succ_lt_succ hi)
    (Nat.zero_lt_succ m) ent) (lift bad) ?_
  intro Λ comp no more
  have u := t.more more
  refine u.casesEntry (i := i+2) (v := 0) (by omega) (by omega) comp ?_ ?_
  · refine useUnique (f := f+2) (u := i+2) (v := 1) (z := 0)
      (by omega) (.tail _ (more uniq)) (.head _) ?_
    exact .clash _ (.head _) (.tail _ (.tail _ no))
  · refine separate (i := i+2) (by omega) u.hj ?_ (.tail _ (.head _))
    exact Fact.known (by have := u.hj; simp only [Pattern.width]; omega)
      (.tail _ (.tail _ (more (lift a))))

def newAssigned (g : Growth m Γ f F r j z) (hi : i < m)
    (s : successor k j ∈ Γ) (cov : coverage f k ∈ Γ) (a : Pattern.eq i j ∈ Γ)
    (bad : (assigned F i).neg ∈ Γ) : Derives m Γ := by
  have atI := moveIndex g.hF g.hz (Fact.equal hi g.hj a).symm g.last
  refine proveAssigned g.hz atI bad ?_
  intro Ω comp no lift
  have t := g.more lift
  refine t.casesEntry (Nat.succ_lt_succ hi) (Nat.zero_lt_succ m) comp ?_ ?_
  · refine separate (Nat.succ_lt_succ hi) t.hj ?_ (.tail _ (lift a))
    exact oldBelow (k := k+1) (Nat.succ_lt_succ hi) (Nat.zero_lt_succ m) t.hj
      (.tail _ (lift s)) (.tail _ (lift cov)) (.head _)
  · exact .clash _ (.head _) (.tail _ (.tail _ no))

def functionalAt (g : Growth m Γ f F r j z) (hi : i < m) (s : successor k j ∈ Γ)
    (cov : coverage f k ∈ Γ) (fn : functional f k ∈ Γ)
    (a : index i j ∈ Γ) (bad : (assigned F i).neg ∈ Γ) : Derives m Γ := by
  refine ifEither (i := i) (f := j) (r := j) a ?_ ?_
  · exact (g.under _).oldAssigned hi (.tail _ s) (.tail _ fn) (.head _) (.tail _ bad)
  · exact (g.under _).newAssigned hi (.tail _ s) (.tail _ cov) (.head _) (.tail _ bad)

def function (g : Growth m Γ f F r j z) (s : successor k j ∈ Γ)
    (cov : coverage f k ∈ Γ) (fn : functional f k ∈ Γ)
    (bad : (functional F j).neg ∈ Γ) : Derives m Γ := by
  refine counterexample (A := implies (index 0 (j+1)) (assigned (F+1) 0)) bad ?_
  refine denyImp (.head _) ?_
  have lift : ∀ {A : Pattern}, A ∈ Γ →
      A.lift ∈ (index 0 (j+1) :: (assigned (F+1) 0).neg ::
        (implies (index 0 (j+1)) (assigned (F+1) 0)).neg :: Γ.map Pattern.lift) :=
    fun {_} h => .tail _ (.tail _ (.tail _ (List.mem_map_of_mem h)))
  exact (g.more lift).functionalAt (k := k+1) (Nat.zero_lt_succ m)
    (lift s) (lift cov) (lift fn) (.head _) (.tail _ (.head _))

end Growth
end Insert
end Decode
end Trace
end Graph

end Evaluation

end Script.Counter
end TimeTravelZF.Aux.Replay.Numeric.Internal
