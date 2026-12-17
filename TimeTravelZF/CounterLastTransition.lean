import TimeTravelZF.CounterPreserve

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

variable {mul : Bool} {X : Nat}

def sameFinal (hk : k < m) (hu : u < m) (hv : v < m) (fn : functional f k ∈ Γ)
    (a : entry f k u ∈ Γ) (b : entry f k v ∈ Γ) : Fact m Γ (.eq u v) := by
  refine ⟨by simp only [Pattern.width]; omega,endAssigned hk (.tail _ fn) ?_⟩
  refine .witness ((entry (f+1) (k+1) 0).conj (unique (f+1) (k+1) 0)) (.head _) ?_
  refine .unpack _ _ (.head _) ?_
  refine useUnique (f := f+1) (u := k+1) (v := 0) (z := u+1) (by omega)
    (.tail _ (.head _)) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (List.mem_map_of_mem (f := Pattern.lift) a)))))) ?_
  refine useUnique (f := f+1) (u := k+1) (v := 0) (z := v+1) (by omega)
    (.tail _ (.tail _ (.head _))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (List.mem_map_of_mem (f := Pattern.lift) b))))))) ?_
  refine Fact.use (A := .eq (u+1) (v+1)) ?_ ?_
  · exact (Fact.equal (j := 0) (by omega) (by omega) (.tail _ (.head _))).trans
      (Fact.equal (by omega) (by omega) (.head _)).symm
  · exact .clash _ (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))

theorem operationFit (mul : Bool) (hx : X < m) (hu : u < m) (hz : z < m) :
    (operation mul X u z).width ≤ m := by
  cases mul
  · change (successor u z).width ≤ m
    rw [succWidth]; omega
  · change (Pattern.ofZF (ZF.Omega.add u X z)).width ≤ m
    rw [Pattern.ofZF_width]
    exact ZF.Omega.scoped_add hu hx hz

def moveOp (hx : X < m) (hz : z < m) (op : operation mul X u z ∈ Γ)
    (e : Fact m Γ (.eq u v)) : Fact m Γ (operation mul X v z) := by
  have h := e.fit
  simp only [Pattern.width] at h
  refine ⟨operationFit _ hx (by omega) hz,(e.under _).use ?_⟩
  refine .replace u v (operation mul (X+1) 0 (z+1))
    (operationFit _ (by omega) (by omega) (by omega)) (.head _) ?_ ?_
  · cases mul <;> exact .tail _ (.tail _ op)
  · cases mul <;> exact .tail _ (.head _)

def moveSucc (hj : j < m) (s : successor k j ∈ Γ) (e : Fact m Γ (.eq k i)) :
    Fact m Γ (successor i j) := by
  have h := e.fit
  simp only [Pattern.width] at h
  refine ⟨by rw [succWidth]; omega,(e.under _).use ?_⟩
  exact .replace k i (successor 0 (j+1)) (by rw [succWidth]; omega)
    (.head _) (.tail _ (.tail _ s)) (.tail _ (.head _))

namespace Growth

def atLast (g : Growth m Γ f F r j z) (hi : i < m) (hv : v < m) (hx : X < m)
    (hk : k < m) (hu : u < m) (s : successor k j ∈ Γ) (fn : functional f k ∈ Γ)
    (endValue : entry f k u ∈ Γ) (op : operation mul X u z ∈ Γ)
    (e : Pattern.eq i k ∈ Γ) (a : entry f i v ∈ Γ)
    (bad : (update mul F X i v).neg ∈ Γ) : Derives m Γ := by
  have hf := g.hf
  have eq := Fact.equal hi hk e
  have t := moveIndex hf hv eq (Fact.known (by rw [entryWidth]; omega) a)
  refine t.use ?_
  have h := sameFinal hk hu hv (.tail _ fn) (.tail _ endValue) (List.Mem.head Γ)
  refine (moveOp hx g.hz (.tail _ op) h).use ?_
  refine ((moveSucc g.hj s eq.symm).under _ |>.under _).use ?_
  exact realizeUpdate g.hj g.hz (.head _) (((g.last.under _).under _).under _)
    (.tail _ (.head _)) (.tail _ (.tail _ (.tail _ bad)))

def transition (g : Growth m Γ f F r j z) (hi : i < m) (hv : v < m) (hx : X < m)
    (hk : k < m) (hu : u < m) (s : successor k j ∈ Γ) (fn : functional f k ∈ Γ)
    (endValue : entry f k u ∈ Γ) (op : operation mul X u z ∈ Γ)
    (next : advances mul f X k ∈ Γ) (mem : Pattern.mem i j ∈ Γ) (a : entry F i v ∈ Γ)
    (bad : (update mul F X i v).neg ∈ Γ) : Derives m Γ := by
  refine g.casesEntry hi hv a ?_ ?_
  · refine allAt (A := Extension.law (k+1) (j+1)) hi (.tail _ s) ?_
    refine .unpack (implies (.mem i j) (index i k)) (implies (index i k) (.mem i j)) (.head _) ?_
    refine mp (A := .mem i j) (B := index i k) (.head _) (.tail _ (.tail _ (.tail _ (.tail _ mem)))) ?_
    refine ifEither (i := i) (f := k) (r := k) (.head _) ?_ ?_
    · exact ((((((g.under _).under _).under _).under _).under _).under _).oldTransition hi hv
        (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (next))))))) (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))
        (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (bad)))))))
    · exact ((((((g.under _).under _).under _).under _).under _).under _).atLast hi hv hx hk hu
        (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (s)))))))
        (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (fn)))))))
        (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (endValue)))))))
        (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (op)))))))
        (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (bad)))))))
  · exact weaken (Strict.Cycle.forward hi g.hj)
      (by simp [List.cons_subset,mem])

end Growth
end Insert
end Decode
end Trace
end Graph

end Evaluation

end Script.Counter
end TimeTravelZF.Aux.Replay.Numeric.Internal
