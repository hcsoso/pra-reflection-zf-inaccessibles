import TimeTravelZF.CertificateParameterBound

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Parameter
open Program PRLogic PRA Scan Assembly
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
variable {n m j k : Nat} {Δ : List (Formula n)} {w x y : Term n}
open Pattern (Slots extend)
open Template
open Walk
open Template.Standard (Stable Admissible renForm increment skip composeSkip)
namespace Slot
variable (slot : Slot n) {σ : Slots n m} {τ : Slots n k} {r : Action n} {c : Nat}

def maximum : {k : Nat} → (Fin k → Nat) → Nat
  | 0, _ => 0
  | _+1, f => max (f 0) (maximum (fun i => f i.succ))

theorem below (f : Fin k → Nat) (i : Fin k) : f i ≤ maximum f := by
  induction k with
  | zero => exact Fin.elim0 i
  | succ k ih =>
    cases i using Fin.cases with
    | zero => exact Nat.le_max_left _ _
    | succ i => exact Nat.le_trans (ih (fun j => f j.succ) i) (Nat.le_max_right _ _)

def termPeak : Term m → Nat
  | .var _ => 0
  | .app f xs => max (peak f) (maximum (fun i => termPeak (xs i)))

def formulaPeak : {m : Nat} → Formula m → Nat
  | _, .falsum => 0
  | _, .eq t u => max (termPeak t) (termPeak u)
  | _, .imp a b => max (formulaPeak a) (formulaPeak b)
  | _, .conj a b => max (formulaPeak a) (formulaPeak b)
  | _, .all a => formulaPeak a
  | _, .ex a => formulaPeak a

def argsEq {k : Nat} {xs ys : Fin k → Term n}
    (h : ∀ i, Proof Δ (.eq (xs i) (ys i))) :
    Proof Δ (.eq (Pattern.args xs) (Pattern.args ys)) := by
  match k with
  | 0 => exact .refl _
  | k+1 =>
    exact mapTwo .nodeCode (h 0)
      (argsEq (xs := fun i : Fin k => xs i.succ) (ys := fun i => ys i.succ) (fun i => h i.succ))

def staticTerm (σ : Fin m → Term n) (x : Term m) (h : termPeak x < slot.arity) :
    Proof Δ (.eq (Pattern.expr σ x) (slot.expr σ x)) := by
  match x with
  | .var i => exact .refl _
  | .app f v =>
    rw [termPeak] at h
    have head := slot.unaffected (Δ := Δ) f (Nat.lt_of_le_of_lt (Nat.le_max_left _ _) h)
    have bound := Nat.lt_of_le_of_lt (Nat.le_max_right _ _) h
    refine mapTwo .nodeCode (.refl _) (mapTwo .nodeCode (.refl _) (mapTwo .nodeCode head ?_))
    exact argsEq (xs := fun i => Pattern.expr σ (v i)) (ys := fun i => slot.expr σ (v i))
      (fun i => staticTerm σ (v i)
        (Nat.lt_of_le_of_lt (below (fun j => termPeak (v j)) i) bound))

def staticForm {m : Nat} (σ : Slots n m) (A : Formula m) (h : formulaPeak A < slot.arity) :
    Proof Δ (.eq (Pattern.form σ A) (slot.form σ A)) := by
  match A with
  | .falsum => exact .refl _
  | .eq x y =>
    rw [formulaPeak] at h
    exact pairMove 1 (slot.staticTerm (σ 0) x (by omega)) (slot.staticTerm (σ 0) y (by omega))
  | .imp a b =>
    rw [formulaPeak] at h
    exact pairMove 3 (staticForm σ a (by omega)) (staticForm σ b (by omega))
  | .conj a b =>
    rw [formulaPeak] at h
    exact pairMove 2 (staticForm σ a (by omega)) (staticForm σ b (by omega))
  | .all a => exact mapTwo .nodeCode (.refl _) (staticForm (extend σ) a h)
  | .ex a => exact mapTwo .nodeCode (.refl _) (staticForm (extend σ) a h)

end Slot
end TimeTravelZF.Arithmetic.Certificate.Parameter
