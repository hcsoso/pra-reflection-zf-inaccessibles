import TimeTravelZF.CertificateSessionMinimumMajorantRowsNegPlan

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Majorant.NegLift
open Coding Aux.Replay.Numeric PRLogic PRA
variable {V : Type} {n : Nat}

structure Data (V : Type) where
  u : Aux.F
  σ : Nat → Aux.Num
  v : V

namespace Data

def mass (u : Aux.F) (σ : Nat → Aux.Num) := max (formulaCode u) (formulaCode (u.substN σ))
def size (P : Plan V) (d : Data V) := max (mass d.u d.σ) (P.cost d.v)
def rank (d : Data V) := formulaCode d.u

inductive Child (P : Plan V) : Data V → Data V → Prop
  | l (a b : Aux.F) (σ : Nat → Aux.Num) (v : V) :
      Child P ⟨.conj a b,σ,v⟩ ⟨a,σ,P.l v⟩
  | r (a b : Aux.F) (σ : Nat → Aux.Num) (v : V) :
      Child P ⟨.conj a b,σ,v⟩ ⟨b,σ,P.r v⟩
  | neg (a : Aux.F) (σ : Nat → Aux.Num) (v : V) :
      Child P ⟨.neg a,σ,v⟩ ⟨a,σ,P.neg v⟩
  | obj (a : Aux.F) (σ : Nat → Aux.Num) (v : V) :
      Child P ⟨.ex a,σ,v⟩ ⟨a,σ,P.obj v⟩
  | num (a : Aux.F) (σ : Nat → Aux.Num) (v : V) :
      Child P ⟨.exN a,σ,v⟩ ⟨a,Aux.under σ,P.num v⟩

theorem leftF (a b : Aux.F) : formulaCode a < formulaCode (.conj a b) :=
  Nat.lt_of_le_of_lt (left_le_pair ..) right
theorem rightF (a b : Aux.F) : formulaCode b < formulaCode (.conj a b) :=
  Nat.lt_of_le_of_lt (right_le_pair ..) right

theorem smaller (P : Plan V) (i j : Data V) (h : Child P i j) : rank j < rank i := by
  cases h with
  | l => exact leftF ..
  | r => exact rightF ..
  | neg | obj | num => exact right

theorem reduced (P : Plan V) (i j : Data V) (h : Child P i j) :
    mass j.u j.σ ≤ mass i.u i.σ := by
  apply Nat.max_le.mpr
  refine ⟨Nat.le_trans (Nat.le_of_lt (smaller P i j h)) (Nat.le_max_left ..),?_⟩
  apply Nat.le_trans _ (Nat.le_max_right ..)
  cases h with
  | l a b σ => exact Nat.le_of_lt (leftF (a.substN σ) (b.substN σ))
  | r a b σ => exact Nat.le_of_lt (rightF (a.substN σ) (b.substN σ))
  | neg a σ => exact Nat.le_of_lt (right (x := 8) (y := formulaCode (a.substN σ)))
  | obj a σ => exact Nat.le_of_lt (right (x := 10) (y := formulaCode (a.substN σ)))
  | num a σ => exact Nat.le_of_lt (right (x := 11) (y := formulaCode (a.substN (Aux.under σ))))

theorem growth (P : Plan V) :
    ∃ f : Bound, ∀ i j, Child P i j → size P j ≤ f.run (size P i) := by
  let maxCost (v : V) := max (max (P.cost (P.l v)) (P.cost (P.r v)))
    (max (P.cost (P.neg v)) (max (P.cost (P.obj v)) (P.cost (P.num v))))
  obtain ⟨f,hf⟩ := uniformBound P.cost (fun i z => maxCost i = z) (by
    intro v h
    obtain ⟨a,b,c,d,e⟩ := P.grows v h
    exact ⟨_,(a.envelope b).envelope (c.envelope (d.envelope e)),fun _ => rfl⟩)
  refine ⟨f,fun i j h => Nat.max_le.mpr ⟨?_,?_⟩⟩
  · exact Nat.le_trans (reduced P i j h) (Nat.le_trans (Nat.le_max_left ..) (f.grow _))
  · obtain ⟨z,hz,rfl⟩ := hf i.v
    apply Nat.le_trans _ (Nat.le_trans hz (f.mono (Nat.le_max_right ..)))
    cases h with
    | l => exact Nat.le_trans (Nat.le_max_left ..) (Nat.le_max_left ..)
    | r => exact Nat.le_trans (Nat.le_max_right ..) (Nat.le_max_left ..)
    | neg => exact Nat.le_trans (Nat.le_max_left ..) (Nat.le_max_right ..)
    | obj => exact Nat.le_trans (Nat.le_max_left ..) (Nat.le_trans (Nat.le_max_right ..) (Nat.le_max_right ..))
    | num => exact Nat.le_trans (Nat.le_max_right ..) (Nat.le_trans (Nat.le_max_right ..) (Nat.le_max_right ..))

end Data

end TimeTravelZF.Arithmetic.Certificate.Majorant.NegLift
