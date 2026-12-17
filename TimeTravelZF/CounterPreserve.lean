import TimeTravelZF.CounterFunctional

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

def realizeUpdate (hu : u < m) (hz : z < m) (s : successor i u ∈ Γ)
    (a : Fact m Γ (entry F u z)) (op : operation mul X v z ∈ Γ)
    (bad : (update mul F X i v).neg ∈ Γ) : Derives m Γ := by
  refine .instanceAt ((successor (i+2) 1).conj
    ((entry (F+2) 1 0).conj (operation mul (X+2) (v+2) 0))).ex u hu bad ?_
  refine .instanceAt ((successor (i+1) (u+1)).conj
    ((entry (F+1) (u+1) 0).conj (operation mul (X+1) (v+1) 0))) z hz
    (by cases mul <;> exact .head _) ?_
  refine .split (successor i u) ((entry F u z).conj (operation mul X v z))
    (by cases mul <;> exact .head _) ?_ ?_
  · exact .clash _ (.tail _ (.tail _ (.tail _ s))) (.head _)
  · refine .split _ _ (.head _) ?_ ?_
    · exact weaken a.proof (keep (fun _ h => .tail _ (.tail _ (.tail _ h))) _)
    · exact .clash _ (.tail _ (.tail _ (.tail _ (.tail _ op)))) (.head _)

namespace Growth

def keepUpdate (g : Growth m Γ f F r j z)
    (old : update mul f X i v ∈ Γ) (bad : (update mul F X i v).neg ∈ Γ) : Derives m Γ := by
  refine .witness _ old (.witness _ (.head _) ?_)
  refine .unpack (successor (i+2) 1) ((entry (f+2) 1 0).conj (operation mul (X+2) (v+2) 0)) (.head _) ?_
  refine .unpack (entry (f+2) 1 0) (operation mul (X+2) (v+2) 0) (.tail _ (.head _)) ?_
  refine realizeUpdate (mul := mul) (X := X+2) (u := 1) (z := 0) (F := F+2) (i := i+2) (v := v+2)
    (by omega) (by omega) (.tail _ (.tail _ (.head _))) ?_ (.tail _ (.head _)) ?_
  · have t := (g.more (Ω := Γ.map Pattern.lift) (fun {_} a => List.mem_map_of_mem a)).more
      (Ω := (Γ.map Pattern.lift).map Pattern.lift) (fun {_} a => List.mem_map_of_mem a)
    refine Growth.carry (f := f+2) (r := r+2) (j := j+2) (z := z+2) ?_ (by omega) (by omega) (.head _)
    exact ⟨t.hf,t.hF,t.hr,t.hj,t.hz,
      .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (t.add)))))),.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (t.point))))))⟩
  · have h := List.mem_map_of_mem (f := Pattern.lift) (List.mem_map_of_mem (f := Pattern.lift) bad)
    cases mul <;> exact .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (h))))))

def oldTransition (g : Growth m Γ f F r j z) (hi : i < m) (hv : v < m)
    (next : advances mul f X k ∈ Γ) (a : Pattern.mem i k ∈ Γ) (e : entry f i v ∈ Γ)
    (bad : (update mul F X i v).neg ∈ Γ) : Derives m Γ := by
  refine allAt (A := every (implies (.mem 1 (k+2)) (atIndex mul (f+2) (X+2) 1))) hi next ?_
  refine allAt (A := implies (.mem (i+1) (k+1)) (atIndex mul (f+1) (X+1) (i+1))) hv
    (by cases mul <;> exact .head _) ?_
  refine mp (A := .mem i k) (B := implies (entry f i v) (update mul f X i v))
    (by cases mul <;> exact .head _) (.tail _ (.tail _ a)) ?_
  refine mp (A := entry f i v) (B := update mul f X i v)
    (.head _) (.tail _ (.tail _ (.tail _ e))) ?_
  exact ((((g.under _).under _).under _).under _).keepUpdate (.head _)
    (.tail _ (.tail _ (.tail _ (.tail _ bad))))

def beginsAgain (g : Growth m Γ f F r j z) (old : begins mul f X ∈ Γ)
    (bad : (begins mul F X).neg ∈ Γ) : Derives m Γ := by
  refine .witness _ old (.witness _ (.head _) ?_)
  refine .unpack (Extension.empty 1) ((entry (f+2) 1 0).conj (start mul (X+2) 0)) (.head _) ?_
  refine .unpack (entry (f+2) 1 0) (start mul (X+2) 0) (.tail _ (.head _)) ?_
  have h := List.mem_map_of_mem (f := Pattern.lift) (List.mem_map_of_mem (f := Pattern.lift) bad)
  refine .instanceAt ((Extension.empty 1).conj
    ((entry (F+4) 1 0).conj (start mul (X+4) 0))).ex 1 (by omega)
    (by cases mul <;> exact .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (h))))))) ?_
  refine .instanceAt ((Extension.empty 2).conj ((entry (F+3) 2 0).conj (start mul (X+3) 0)))
    0 (by omega) (by cases mul <;> exact .head _) ?_
  refine .split (Extension.empty 1) ((entry (F+2) 1 0).conj (start mul (X+2) 0))
    (by cases mul <;> exact .head _) ?_ ?_
  · exact .clash _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.head _)
  · refine .split _ _ (.head _) ?_ ?_
    · have t := (g.more (Ω := Γ.map Pattern.lift) (fun {_} a => List.mem_map_of_mem a)).more
        (Ω := (Γ.map Pattern.lift).map Pattern.lift) (fun {_} a => List.mem_map_of_mem a)
      refine Fact.use (A := entry (F+2) 1 0) ?_ (.clash _ (.head _) (.tail _ (.head _)))
      refine Growth.carry (f := f+2) (r := r+2) (j := j+2) (z := z+2) ?_
        (by omega) (by omega) (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
      exact ⟨t.hf,t.hF,t.hr,t.hj,t.hz,
        .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (t.add)))))))))),.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (t.point))))))))))⟩
    · exact .clash _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.head _)

end Growth
end Insert
end Decode
end Trace
end Graph

end Evaluation

end Script.Counter
end TimeTravelZF.Aux.Replay.Numeric.Internal
