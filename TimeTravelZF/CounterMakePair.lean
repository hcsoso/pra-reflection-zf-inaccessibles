import TimeTravelZF.CounterDecode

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

def withPair (hi : i < m) (hj : j < m)
    (sub : Derives (m+1) (pair 0 (i+1) (j+1) :: Γ.map Pattern.lift)) : Derives m Γ := by
  refine .cut (Pattern.ofZF ZF.pairing)
    (Nat.le_trans (by decide : (Pattern.ofZF ZF.pairing).width ≤ 0) (Nat.zero_le _))
    ?_ (.ax .pairing trivial (.head _))
  refine allAt (A := every (pair 0 2 1).ex) hi (.head _) ?_
  refine allAt (A := (pair 0 (i+2) 1).ex) hj (.head _) ?_
  refine .witness (pair 0 (i+1) (j+1)) (.head _) ?_
  exact weaken sub (keep (fun _ h => .tail _ (.tail _ (.tail _ h))) _)

def makeOrdered (p : Parts m Γ f i v r l) (h : (ordered i v f).neg ∈ Γ) : Derives m Γ := by
  refine .instanceAt ((pair 1 (i+2) (i+2)).conj
    ((pair 0 (i+2) (v+2)).conj (pair (f+2) 1 0))).ex r p.hr h ?_
  refine .instanceAt ((pair (r+1) (i+1) (i+1)).conj
    ((pair 0 (i+1) (v+1)).conj (pair (f+1) (r+1) 0))) l p.hl (.head _) ?_
  refine .split (pair r i i) ((pair l i v).conj (pair f r l)) (.head _) ?_ ?_
  · exact .clash _ (.tail _ (.tail _ (.tail _ p.one))) (.head _)
  · refine .split (pair l i v) (pair f r l) (.head _) ?_ ?_
    · exact .clash _ (.tail _ (.tail _ (.tail _ (.tail _ p.two)))) (.head _)
    · exact .clash _ (.tail _ (.tail _ (.tail _ (.tail _ p.outer)))) (.head _)

theorem pairWidth (f i v : Nat) :
    (pair f i v).width = max (f+1) (max (i+1) (v+1)) := by
  simp only [Strict.Cycle.pair,Strict.Cycle.spec,Strict.Cycle.sides,implies,every,Pattern.width]
  omega

theorem orderedWidth (i v f : Nat) :
    (ordered i v f).width = max (f+1) (max (i+1) (v+1)) := by
  change (((pair 1 (i+2) (i+2)).conj
    ((pair 0 (i+2) (v+2)).conj (pair (f+2) 1 0))).ex.ex).width = _
  simp only [Pattern.width,pairWidth]
  omega

theorem entryWidth (f i v : Nat) :
    (entry f i v).width = max (f+1) (max (i+1) (v+1)) := by
  change (((Pattern.mem 0 (f+1)).conj (ordered (i+1) (v+1) 0)).ex).width = _
  simp only [Pattern.width,orderedWidth]
  omega

def existsPair (hi : i < m) (hv : v < m) : Fact m Γ (ordered (i+1) (v+1) 0).ex := by
  refine ⟨by rw [Pattern.width,orderedWidth]; omega, ?_⟩
  refine withPair hi hi ?_
  refine withPair (i := i+1) (j := v+1) (by omega) (by omega) ?_
  refine withPair (i := 1) (j := 0) (by omega) (by omega) ?_
  refine .instanceAt (ordered (i+4) (v+4) 0) 0 (by omega)
    (.tail _ (.tail _ (.tail _ (.head _)))) ?_
  refine makeOrdered (i := i+3) (v := v+3) (f := 0) (r := 2) (l := 1) ?_ (.head _)
  exact ⟨by omega,by omega,by omega,by omega,by omega,
    .tail _ (.tail _ (.tail _ (.head _))),.tail _ (.tail _ (.head _)),.tail _ (.head _)⟩

def withOrdered (hi : i < m) (hv : v < m)
    (sub : Derives (m+1) (ordered (i+1) (v+1) 0 :: Γ.map Pattern.lift)) : Derives m Γ :=
  (existsPair hi hv).use (.witness _ (.head _)
    (weaken sub (keep (fun _ e => .tail _ e) _)))

def makeEntry (hf : f < m) (hi : i < m) (hv : v < m) (hr : r < m)
    (p : ordered i v r ∈ Γ) (mem : Fact m Γ (.mem r f)) : Fact m Γ (entry f i v) := by
  refine ⟨by rw [entryWidth]; omega, ?_⟩
  refine .instanceAt ((Pattern.mem 0 (f+1)).conj (ordered (i+1) (v+1) 0)) r hr (.head _) ?_
  refine .split (.mem r f) (ordered i v r) (.head _) ?_ ?_
  · exact weaken mem.proof (keep (fun _ e => .tail _ (.tail _ e)) _)
  · exact .clash _ (.tail _ (.tail _ (.tail _ p))) (.head _)

def movePair (hi : i < m) (hv : v < m) (e : Fact m Γ (.eq r u)) (p : ordered i v r ∈ Γ) :
    Fact m Γ (ordered i v u) := by
  have hr := e.fit
  simp only [Pattern.width] at hr
  refine ⟨by rw [orderedWidth]; omega,(e.under _).use ?_⟩
  exact .replace r u (ordered (i+1) (v+1) 0) (by rw [orderedWidth]; omega)
    (.head _) (.tail _ (.tail _ p)) (.tail _ (.head _))

end Decode
end Trace
end Graph

end Evaluation

end Script.Counter
end TimeTravelZF.Aux.Replay.Numeric.Internal
