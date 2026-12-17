import TimeTravelZF.CounterTraceSeed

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

def through (i t : Nat) := ((Pattern.mem 0 (t+1)).conj (.mem (i+1) 0)).ex
def iffP (A B : Pattern) := (implies A B).conj (implies B A)
def unionOf (F t : Nat) := every (iffP (.mem 0 (F+1)) (through 0 (t+1)))
def option (i f r : Nat) := ((Pattern.mem i f).neg.conj (Pattern.eq i r).neg).neg
def adjoin (f r F : Nat) := every (iffP (.mem 0 (F+1)) (option 0 (f+1) (r+1)))

def unionWitness (hl : l < m)
    (sub : Derives (m+1) (unionOf 0 (l+1) :: Γ.map Pattern.lift)) : Derives m Γ := by
  refine .cut (Pattern.ofZF ZF.union)
    (Nat.le_trans (by decide : (Pattern.ofZF ZF.union).width ≤ 0) (Nat.zero_le _))
    ?_ (.ax .union trivial (.head _))
  refine allAt (A := (unionOf 0 1).ex) hl (.head _) ?_
  refine .witness (unionOf 0 (l+1)) (.head _) ?_
  exact weaken sub (keep (fun _ e => .tail _ (.tail _ e)) _)

def pick (hi : i < m) (e : Fact m Γ (.eq i j)) (a : Fact m Γ (.mem j k)) :
    Fact m Γ (.mem i k) := by
  have h := a.fit
  simp only [Pattern.width] at h
  refine ⟨by simp only [Pattern.width]; omega, Fact.combine (e.symm.under _) (a.under _) ?_⟩
  exact .replace j i (.mem 0 (k+1)) (by simp only [Pattern.width]; omega)
    (.tail _ (.head _)) (.head _) (.tail _ (.tail _ (.head _)))

def exhibit (hj : j < m) (a : Fact m Γ (.mem j l)) (b : Fact m Γ (.mem i j))
    (bad : (through i l).neg ∈ Γ) : Derives m Γ := by
  refine .instanceAt ((Pattern.mem 0 (l+1)).conj (.mem (i+1) 0)) j hj bad ?_
  refine .split (.mem j l) (.mem i j) (.head _) ?_ ?_
  · exact weaken a.proof (keep (fun _ h => .tail _ h) _)
  · exact weaken b.proof (keep (fun _ h => .tail _ h) _)

def ifEither (e : option i f r ∈ Γ) (a : Derives m (.mem i f :: Γ))
    (b : Derives m (.eq i r :: Γ)) : Derives m Γ := by
  refine .split (Pattern.mem i f).neg (Pattern.eq i r).neg e ?_ ?_
  · exact .doubleNeg _ (.head _) (weaken a (keep (fun _ h => .tail _ h) _))
  · exact .doubleNeg _ (.head _) (weaken b (keep (fun _ h => .tail _ h) _))

def buildThrough (hi : i < m) (hf : f < m) (hr : r < m) (hu : u < m) (hl : l < m)
    (s : pair u r r ∈ Γ) (t : pair l f u ∈ Γ) (e : option i f r ∈ Γ)
    (bad : (through i l).neg ∈ Γ) : Derives m Γ := by
  refine ifEither e ?_ ?_
  · exact exhibit hf ((first hl hf t).under _)
      (Fact.known (by simp only [Pattern.width]; omega) (.head _)) (.tail _ bad)
  · exact exhibit hu ((second hl hu t).under _)
      (pick hi (Fact.equal hi hr (.head _)) ((first hu hr s).under _)) (.tail _ bad)

def decompose (hi : i < m) (hf : f < m) (hr : r < m) (hu : u < m) (hl : l < m)
    (s : pair u r r ∈ Γ) (t : pair l f u ∈ Γ) (a : Pattern.mem v l ∈ Γ)
    (b : Pattern.mem i v ∈ Γ) (hv : v < m) (no : (option i f r).neg ∈ Γ) : Derives m Γ := by
  refine .doubleNeg ((Pattern.mem i f).neg.conj (Pattern.eq i r).neg) no ?_
  refine .unpack _ _ (.head _) ?_
  have h := Fact.known (m := m) (A := .mem i v) (by simp only [Pattern.width]; omega) b
  refine casesPair (.tail _ (.tail _ (.tail _ t)))
    (Fact.known (by simp only [Pattern.width]; omega) (.tail _ (.tail _ (.tail _ a)))) ?_ ?_
  · refine Fact.use (A := .mem i f) ?_ (.clash _ (.head _) (.tail _ (.tail _ (.head _))))
    exact ((((h.under _).under _).under _).under _).target (Fact.equal hv hf (.head _))
  · refine Fact.use (A := .eq i r) ?_ (.clash _ (.head _) (.tail _ (.tail _ (.tail _ (.head _)))))
    exact singleton hr (.tail _ (.tail _ (.tail _ (.tail _ s))))
      (((((h.under _).under _).under _).under _).target (Fact.equal hv hu (.head _)))

def fromThrough (hi : i < m) (hf : f < m) (hr : r < m) (hu : u < m) (hl : l < m)
    (s : pair u r r ∈ Γ) (t : pair l f u ∈ Γ) (a : through i l ∈ Γ)
    (bad : (option i f r).neg ∈ Γ) : Derives m Γ := by
  refine .witness _ a ?_
  refine .unpack (.mem 0 (l+1)) (.mem (i+1) 0) (.head _) ?_
  refine decompose (i := i+1) (f := f+1) (r := r+1) (u := u+1) (l := l+1)
    (by omega) (by omega) (by omega) (by omega) (by omega) ?_ ?_
    (.head _) (.tail _ (.head _)) (by omega) ?_
  · exact .tail _ (.tail _ (.tail _ (List.mem_map_of_mem (f := Pattern.lift) s)))
  · exact .tail _ (.tail _ (.tail _ (List.mem_map_of_mem (f := Pattern.lift) t)))
  · exact .tail _ (.tail _ (.tail _ (List.mem_map_of_mem (f := Pattern.lift) bad)))

end Insert
end Decode
end Trace
end Graph

end Evaluation

end Script.Counter
end TimeTravelZF.Aux.Replay.Numeric.Internal
