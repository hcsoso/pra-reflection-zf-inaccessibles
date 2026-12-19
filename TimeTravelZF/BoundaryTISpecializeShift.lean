import TimeTravelZF.BoundaryTISpecializeObject
set_option autoImplicit false
namespace TimeTravelZF.Inaccessible.Induction.Transfer.Specialize
open Arithmetic Arithmetic.Program PRLogic PRA
open Aux Aux.Replay.Numeric Aux.Replay.Numeric.Internal Script.Scan TreeScan Lowering
open TreeScan.Library TreeScan.Library.Partial
variable {n : Nat} {Δ : List (Formula n)}
open Inaccessible.Deduction.Permanent.Merge.Reserve.History (numberSubst)
open TreeScan.Travel.Inputs
open Source.Quote (form)
open Library.Encode (val)
open NumericBridge (frameOf)
open Source.Quote (num)
open Literal (numeral protect)
variable {w g : Term n}

open Matrix (objects)
variable {o k : Nat}

theorem fixed (A : F) (h : A.obj ≤ o) (ρ : Nat → Nat) (same : ∀ i < o, ρ i = i) :
    A.rename ρ = A := by
  induction A generalizing o ρ <;> simp only [F.obj,Nat.max_le,F.rename] at *
  case ex A ih =>
    refine congrArg F.ex (ih (o := o+1) (by omega) _ ?_)
    intro j hj
    cases j with
    | zero => rfl
    | succ j => exact congrArg Nat.succ (same j (Nat.lt_of_succ_lt_succ hj))
  case conj A B ih jk => rw [ih h.1 _ same,jk h.2 _ same]
  case neg A ih => exact congrArg F.neg (ih h _ same)
  case exN A ih => exact congrArg F.exN (ih h _ same)
  all_goals first
    | rfl
    | rw [same _ h.1,same _ h.2]
    | rw [same _ h]

theorem bounded (A : F) {m : Nat} (h : A.obj ≤ m) (ρ : Nat → Nat)
    (bound : ∀ i < m, ρ i < o) : (A.rename ρ).obj ≤ o := by
  induction A generalizing o m ρ <;> simp only [F.obj,Nat.max_le,F.rename] at *
  case ex A ih =>
    refine Nat.sub_le_iff_le_add.mpr (ih (m := m+1) (by omega) _ ?_)
    intro j hj
    cases j with
    | zero => exact Nat.zero_lt_succ _
    | succ j => exact Nat.succ_lt_succ (bound j (Nat.lt_of_succ_lt_succ hj))
  case conj A B ih jk => exact ⟨ih h.1 _ bound,jk h.2 _ bound⟩
  case neg A ih => exact ih h _ bound
  case exN A ih => exact ih h _ bound
  all_goals first
    | exact Nat.zero_le _
    | exact ⟨bound _ h.1,bound _ h.2⟩
    | exact bound _ h

def stage (B : F) (k : Nat) := (objects k B).rename (fun i => i+k)
def inside (B : F) (k : Nat) := (objects k B).rename (ZF.up (fun i => i+(k+1)))

theorem step (B : F) (k : Nat) : (inside B k).inst k = stage B k := by
  unfold inside stage F.inst
  rw [F.rename_comp]
  congr 1
  funext i
  cases i <;> simp [ZF.up,ZF.push] <;> omega

theorem finish (B : F) : stage B 0 = B :=
  fixed B (Nat.le_refl _) _ (fun _ _ => rfl)

theorem boundStage (B : F) (h : B.obj ≤ o) (le : k ≤ o) : (stage B k).obj ≤ o := by
  have e : (objects k B).obj = B.obj - k := by
    clear le
    induction k with
    | zero => rfl
    | succ k ih => simp only [objects,F.obj,ih,Nat.sub_sub]
  exact bounded _ (m := o-k) (by rw [e];omega) _ (by intro i hi; omega)

theorem start (B : F) (h : B.obj ≤ o) : stage B o = objects o B := by
  have c : (objects o B).obj ≤ 0 := by
    have e : B.Fits (0+o) B.num := ⟨by omega,Nat.le_refl _⟩
    exact (Matrix.objectsFit e).1
  exact fixed _ c _ (by intro i hi;omega)


end TimeTravelZF.Inaccessible.Induction.Transfer.Specialize
