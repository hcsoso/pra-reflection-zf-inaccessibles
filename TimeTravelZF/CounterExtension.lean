import TimeTravelZF.CounterCompare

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

namespace Extension
variable {m i j : Nat} {Γ Ω : List Pattern} {A B : Pattern}

theorem keep (e : Γ ⊆ Ω) (A : Pattern) : A :: Γ ⊆ A :: Ω :=
  List.cons_subset_cons _ e

theorem shift (e : Γ ⊆ Ω) : Γ.map Pattern.lift ⊆ Ω.map Pattern.lift := by
  intro a ha
  obtain ⟨b,h,rfl⟩ := List.mem_map.mp ha
  exact List.mem_map.mpr ⟨b,e h,rfl⟩

def weaken {m : Nat} {Γ Ω : List Pattern} (h : Derives m Γ) (e : Γ ⊆ Ω) : Derives m Ω := by
  match h with
  | .clash A y n => exact .clash A (e y) (e n)
  | .refl x n => exact .refl x (e n)
  | .replace x y A sc a b c => exact .replace x y A sc (e a) (e b) (e c)
  | .ax I ok no => exact .ax I ok (e no)
  | .arbitrary sub => exact .arbitrary (weaken sub (shift e))
  | .unpack A B mem sub => exact .unpack A B (e mem) (weaken sub (keep (keep e B) A))
  | .split A B mem l r => exact .split A B (e mem) (weaken l (keep e _)) (weaken r (keep e _))
  | .witness A mem sub => exact .witness A (e mem) (weaken sub (keep (shift e) _))
  | .instanceAt A x lt mem sub => exact .instanceAt A x lt (e mem) (weaken sub (keep e _))
  | .doubleNeg A mem sub => exact .doubleNeg A (e mem) (weaken sub (keep e _))
  | .cut A fit l r => exact .cut A fit (weaken l (keep e _)) (weaken r (keep e _))
termination_by structural h

def implies (A B : Pattern) := (A.conj B.neg).neg
def every (A : Pattern) := A.neg.ex.neg
def incl (i j : Nat) := implies (.mem 0 (i+1)) (.mem 0 (j+1))
def same (i j : Nat) := every ((incl i j).conj (incl j i))
def clause (i j : Nat) := implies (same i j) (.eq i j)

/-- To close a denied equality it suffices to refute a distinguishing
member, in either direction, in the once-lifted context. -/
def ext (hi : i < m) (hj : j < m) (bad : (Pattern.eq i j).neg ∈ Γ)
    (l : Derives (m+1) (.mem 0 (i+1) :: .neg (.mem 0 (j+1)) :: Γ.map Pattern.lift))
    (r : Derives (m+1) (.mem 0 (j+1) :: .neg (.mem 0 (i+1)) :: Γ.map Pattern.lift)) :
    Derives m Γ := by
  refine .cut (Pattern.ofZF ZF.extensionality) (by
    rw [Pattern.ofZF_width]; exact Nat.le_trans (by decide : ZF.extensionality.freeBound ≤ 0) (Nat.zero_le _)) ?_
    (.ax .extensionality trivial (.head _))
  refine .instanceAt (every (clause 1 0)).neg i hi (.head _) ?_
  refine .doubleNeg (every (clause (i+1) 0)) (.head _) ?_
  refine .instanceAt (clause (i+1) 0).neg j hj (.head _) ?_
  refine .doubleNeg (clause i j) (.head _) ?_
  refine .split (same i j) (.neg (.eq i j)) (.head _) ?_ ?_
  · refine .doubleNeg (Pattern.ex ((incl i j).conj (incl j i)).neg) (.head _) ?_
    refine .witness _ (.head _) ?_
    refine .split (incl i j) (incl j i) (.head _) ?_ ?_
    · refine .doubleNeg (.conj (.mem 0 (i+1)) (.neg (.mem 0 (j+1)))) (.head _) ?_
      refine .unpack _ _ (.head _) (weaken l (keep (keep ?_ _) _))
      intro x hx
      simp only [List.map_cons,List.mem_cons]
      simp only [hx, or_true]
    · refine .doubleNeg (.conj (.mem 0 (j+1)) (.neg (.mem 0 (i+1)))) (.head _) ?_
      refine .unpack _ _ (.head _) (weaken r (keep (keep ?_ _) _))
      intro x hx
      simp only [List.map_cons,List.mem_cons]
      simp only [hx, or_true]
  · exact .clash (.neg (.eq i j)) (by simp only [List.mem_cons, bad, or_true]) (.head _)

end Extension

end Evaluation

end Script.Counter
end TimeTravelZF.Aux.Replay.Numeric.Internal
