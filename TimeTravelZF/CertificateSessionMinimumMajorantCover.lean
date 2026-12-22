import TimeTravelZF.CertificateSessionMinimumMajorant
import TimeTravelZF.CertificateParameterExpr

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Majorant
open Coding Program Stopping PRLogic Scan
open Parameter
open Pattern (eval consEval numeralEval)

inductive Covers (b : Nat) : Nat → Nat → Prop
  | fixed (x : Nat) : Covers b x x
  | small {x y : Nat} (h : y ≤ b) : Covers b x y
  | join {x y u v : Nat} (l : Covers b x u) (r : Covers b y v) :
      Covers b (node x y) (node u v)

def square : Bound where
  run x := node x x
  code := Program.nodeCode.apply₂ (.proj 0) (.proj 0)
  correct n := by rw [app₂,project,eval_nodeCode]; rfl
  grow n := Nat.le_trans (left_le_pair ..) (Nat.le_succ _)
  mono {i j} h := by
    simp only [node,pair,Nat.lt_irrefl,ite_false]
    have := Nat.mul_le_mul h h
    omega

theorem below {x y k : Nat} (l : x ≤ k) (r : y ≤ k) : node x y ≤ square.run k := by
  change node x y ≤ node k k
  have := Nat.mul_le_mul l l
  have := Nat.mul_le_mul r r
  unfold node pair
  split <;> split <;> omega

theorem left {x y : Nat} : x < node x y := Nat.lt_succ_of_le (left_le_pair ..)
theorem right {x y : Nat} : y < node x y := Nat.lt_succ_of_le (right_le_pair ..)

variable {n m b x y u v : Nat} {ρ : Fin n → Nat} {a c : Term n}

namespace Covers

theorem bound (h : Covers b x y) : y ≤ square.iter x (max x b) := by
  induction h with
  | fixed x => exact Nat.le_trans (Nat.le_max_left ..) (square.iterGrow ..)
  | small h => exact Nat.le_trans (Nat.le_trans h (Nat.le_max_right ..)) (square.iterGrow ..)
  | @join i j s t _ _ l r =>
    have hl : i ≤ pair i j := left_le_pair ..
    have hr : j ≤ pair i j := right_le_pair ..
    change node s t ≤ square.run (square.iter (pair i j) (max (node i j) b))
    apply Majorant.below
    · exact Nat.le_trans l (Nat.le_trans (square.iterLe hl _) (square.iterMono (by unfold node; omega) _))
    · exact Nat.le_trans r (Nat.le_trans (square.iterLe hr _) (square.iterMono (by unfold node; omega) _))

theorem weaken (h : Covers b x y) (le : b ≤ u) : Covers u x y := by
  induction h with
  | fixed => exact .fixed _
  | small h => exact .small (Nat.le_trans h le)
  | join _ _ i j => exact .join i j

theorem consAt (l : Covers b x (eval ρ a)) (r : Covers b y (eval ρ c)) :
    Covers b (node x y) (eval ρ (cons a c)) := by
  rw [consEval]
  exact .join l r

theorem num (x : Nat) : Covers b x (eval ρ (.numeral x)) := by
  rw [numeralEval]
  exact .fixed _

end Covers

structure Symbols (S : Slot n) (ρ : Fin n → Nat) (b : Nat) : Prop where
  ternary : ∀ i, eval ρ (S.symbols i) ≤ b
  unary : ∀ i, eval ρ (RootCode.gate (S.unarySymbols i)) ≤ b

variable {S : Slot n}
theorem code (h : Symbols S ρ b) (p : Program m) :
    Covers b (program p) (eval ρ (S.code p)) := by
  induction p using Program.rec
      (motive_2 := fun _ _ xs => Covers b (args xs) (eval ρ (S.many xs))) with
  | zero | succ | proj => exact Covers.num _
  | comp f xs ih ix =>
    rw [Slot.code]
    split
    · exact .small (h.ternary _)
    · exact .consAt (.num 3) (.consAt (.num _) (.consAt ih ix))
  | recNat f g ih ig =>
    rw [Slot.code,Slot.recOutput]
    split
    · exact .consAt (.num 4) (.consAt ih ig)
    · exact .small (h.unary _)
  | nil => exact .fixed 0
  | cons _ _ ih ix => exact .consAt ih ix

theorem tuple {xs : Fin m → Nat} {ys : Fin m → Term n}
    (h : ∀ i, Covers b (xs i) (eval ρ (ys i))) :
    Covers b (vector xs) (eval ρ (Pattern.args ys)) := by
  induction m with
  | zero => exact .fixed 0
  | succ m ih => exact .consAt (h 0) (ih (fun j => h j.succ))

theorem expression (h : Symbols S ρ b) {σ : Fin m → Term n}
    (hs : ∀ i, eval ρ (σ i) ≤ b) (t : Term m) :
    Covers b (term t) (eval ρ (S.expr σ t)) := by
  induction t with
  | var i => exact .small (hs i)
  | app f xs ih =>
    exact .consAt (.num 1) (.consAt (.num _) (.consAt (code h f) (tuple ih)))

end TimeTravelZF.Arithmetic.Certificate.Majorant
