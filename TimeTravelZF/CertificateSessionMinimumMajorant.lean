import TimeTravelZF.InstructionCode
import TimeTravelZF.ProgramEval

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Majorant
open Program Stopping
open Aux.Replay.Numeric (maximum eval_maximum)

structure Bound where
  run : Nat → Nat
  code : Program 1
  correct : ∀ n, code.eval (Fin.cases n Fin.elim0) = run n
  grow : ∀ n, n ≤ run n
  mono : ∀ {m n}, m ≤ n → run m ≤ run n

namespace Bound
variable (f g : Bound)

def same : Bound := ⟨id,.proj 0,fun _ => rfl,fun _ => Nat.le_refl _,fun h => h⟩
def next : Bound := ⟨Nat.succ,.succ,fun _ => rfl,Nat.le_succ,fun h => Nat.succ_le_succ h⟩

def floor (k : Nat) : Bound where
  run n := max k n
  code := maximum (constNat 1 k) (.proj 0)
  correct n := by rw [eval_maximum, eval_constNat]; rfl
  grow _ := Nat.le_max_right _ _
  mono h := Nat.max_le.mpr ⟨Nat.le_max_left ..,Nat.le_trans h (Nat.le_max_right ..)⟩

def sup : Bound where
  run n := max (f.run n) (g.run n)
  code := maximum f.code g.code
  correct n := by rw [eval_maximum,f.correct,g.correct]
  grow n := Nat.le_trans (f.grow n) (Nat.le_max_left ..)
  mono h := Nat.max_le.mpr ⟨Nat.le_trans (f.mono h) (Nat.le_max_left ..),
    Nat.le_trans (g.mono h) (Nat.le_max_right ..)⟩

def after : Bound where
  run n := f.run (g.run n)
  code := f.code.apply₁ g.code
  correct n := by rw [app₁,g.correct,f.correct]
  grow n := Nat.le_trans (g.grow n) (f.grow _)
  mono h := f.mono (g.mono h)

def iter : Nat → Nat → Nat
  | 0, x => x
  | j+1, x => f.run (iter j x)

theorem iterMono {u v : Nat} (h : u ≤ v) (j : Nat) : f.iter j u ≤ f.iter j v := by
  induction j with
  | zero => exact h
  | succ j ih => exact f.mono ih

theorem iterLe {i j : Nat} (h : i ≤ j) (u : Nat) : f.iter i u ≤ f.iter j u := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih => exact Nat.le_trans ih (f.grow _)

theorem iterGrow (j u : Nat) : u ≤ f.iter j u := f.iterLe (Nat.zero_le j) u

def loop : Program 2 := .recNat (.proj 0) (f.code.apply₁ (.proj 1))
theorem loopEq (j x : Nat) : f.loop.eval (two j x) = f.iter j x := by
  induction j with
  | zero => rfl
  | succ j ih =>
    change f.code.eval (Fin.cases (f.loop.eval (two j x)) Fin.elim0) = _
    rw [ih,f.correct,iter]

def repeatAt (count : Bound) : Bound where
  run n := f.iter (count.run n) (g.run n)
  code := f.loop.apply₂ count.code g.code
  correct n := by rw [app₂,count.correct,g.correct,loopEq]
  grow n := Nat.le_trans (g.grow n) (f.iterGrow _ _)
  mono h := Nat.le_trans (f.iterMono (g.mono h) _) (f.iterLe (count.mono h) _)

def binary := f.code.apply₁ (maximum (.proj (0 : Fin 2)) (.proj 1))

theorem binaryEq (x y : Nat) : f.binary.eval (two x y) = f.run (max x y) := by
  rw [binary,app₁,eval_maximum,project,project,first₂,last₂,correct]

end Bound

variable {m n : Nat}
def controls (p : Program n) (f : Bound) :=
  ∀ (u : Nat) (x : Fin n → Nat), (∀ i, x i ≤ u) → p.eval x ≤ f.run u
def controlsArgs (p : Arguments n m) (f : Bound) :=
  ∀ (u : Nat) (x : Fin n → Nat), (∀ i, x i ≤ u) → ∀ j, p.eval x j ≤ f.run u

theorem recursion {p : Program n} {q : Program (n+2)} {f g : Bound}
    (base : controls p f) (step : controls q g) :
    controls (.recNat p q) (g.repeatAt f .same) := by
  intro u x hx
  let y := fun i : Fin n => x i.succ
  have aux (j : Nat) (hj : j ≤ u) :
      (Program.recNat p q).eval (Fin.cases j y) ≤ g.iter j (f.run u) := by
    induction j with
    | zero => exact base u y (fun i => hx i.succ)
    | succ j ih =>
      let v := g.iter j (f.run u)
      have h : u ≤ v := Nat.le_trans (f.grow u) (g.iterGrow ..)
      apply step v (Fin.cases j (Fin.cases ((Program.recNat p q).eval (Fin.cases j y)) y))
      intro i
      exact Fin.cases (Nat.le_trans (by omega : j ≤ u) h)
        (Fin.cases (ih (by omega)) (fun a => Nat.le_trans (hx a.succ) h)) i
  have e : x = Fin.cases (x 0) y := by funext i; exact Fin.cases rfl (fun _ => rfl) i
  exact Nat.le_trans (show (Program.recNat p q).eval x ≤ g.iter (x 0) (f.run u) from
    Nat.le_trans (Nat.le_of_eq (congrArg (Program.eval (.recNat p q)) e)) (aux _ (hx 0))) (g.iterLe (hx 0) _)

theorem majorize (p : Program n) : ∃ f : Bound, controls p f := by
  induction p using Program.rec
      (motive_2 := fun _ _ xs => ∃ f : Bound, controlsArgs xs f) with
  | zero => exact ⟨.same,fun _ _ _ => Nat.zero_le _⟩
  | succ => exact ⟨.next,fun _ _ h => Nat.succ_le_succ (h 0)⟩
  | proj i => exact ⟨.same,fun _ _ h => h i⟩
  | comp f xs ih ix =>
    obtain ⟨b,hb⟩ := ih
    obtain ⟨c,hc⟩ := ix
    exact ⟨b.after c,fun u x h => hb _ _ (hc u x h)⟩
  | recNat f g ih ig =>
    obtain ⟨b,hb⟩ := ih
    obtain ⟨c,hc⟩ := ig
    exact ⟨_,recursion hb hc⟩
  | nil => exact ⟨.same,fun _ _ _ i => Fin.elim0 i⟩
  | cons f xs ih ix =>
    obtain ⟨b,hb⟩ := ih
    obtain ⟨c,hc⟩ := ix
    refine ⟨b.sup c,fun u x h j => ?_⟩
    exact Fin.cases (Nat.le_trans (hb u x h) (Nat.le_max_left ..))
      (fun i => Nat.le_trans (hc u x h i) (Nat.le_max_right ..)) j

end TimeTravelZF.Arithmetic.Certificate.Majorant
