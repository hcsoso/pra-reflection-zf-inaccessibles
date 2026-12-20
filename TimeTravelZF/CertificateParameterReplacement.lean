import TimeTravelZF.CertificateParameterCasts

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Parameter.Slot
open Program PRLogic PRA
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
variable {n m d : Nat} {Δ Γ : List (Formula n)} {A B : Formula n} {x y z : Term n}

namespace Replacement
variable (a : Term n) (f : Program m) (xs ys : Fin m → Term n)

def prefixArgs (k : Nat) (i : Fin m) := if i.val < k then ys i else xs i

def atSlot (k : Fin m) : Formula (n+1) :=
  .eq (rise a) (.app f (fun i =>
    if i = k then .var 0 else rise (prefixArgs xs ys k.val i)))

theorem atTerm (k : Fin m) (t : Term n) :
    (atSlot a f xs ys k).instantiate t =
      .eq a (.app f (fun i => if i = k then t else prefixArgs xs ys k.val i)) := by
  simp only [atSlot, Formula.instantiate, Formula.subst, Term.subst, dropRise]
  apply congrArg (Formula.eq a)
  apply congrArg (Term.app f)
  funext i
  by_cases h : i = k <;> simp only [h,ite_true,ite_false,Term.subst,Fin.cases_zero,dropRise]

def part (j : Nat) := Formula.eq a (.app f (prefixArgs xs ys j))

theorem before (k : Fin m) :
    (atSlot a f xs ys k).instantiate (xs k) = part a f xs ys k.val := by
  rw [atTerm,part]
  apply congrArg (Formula.eq a)
  apply congrArg (Term.app f)
  funext i
  by_cases h : i = k <;> simp [h,prefixArgs]

theorem after (k : Fin m) :
    (atSlot a f xs ys k).instantiate (ys k) = part a f xs ys (k.val+1) := by
  rw [atTerm,part]
  apply congrArg (Formula.eq a)
  apply congrArg (Term.app f)
  funext i
  by_cases h : i = k
  · simp [h,prefixArgs]
  · have ne : i.val ≠ k.val := fun e => h (Fin.ext e)
    have same : i.val < k.val+1 ↔ i.val < k.val := by omega
    simp [h,prefixArgs,same]

theorem first : part a f xs ys 0 = .eq a (.app f xs) := by
  have e : prefixArgs xs ys 0 = xs := by funext i; simp [prefixArgs]
  rw [part,e]

theorem last : part a f xs ys m = .eq a (.app f ys) := by
  have e : prefixArgs xs ys m = ys := by funext i; simp [prefixArgs,i.isLt]
  rw [part,e]

variable {a f xs ys}
def stages (p : Proof Δ (.eq a (.app f xs))) (q : ∀ i, Proof Δ (.eq (xs i) (ys i)))
    (k : Nat) (hk : k ≤ m) : Proof Δ (part a f xs ys k) := by
  induction k with
  | zero => exact (congrArg (Proof Δ) (first a f xs ys)).mpr p
  | succ k ih =>
    let i : Fin m := ⟨k,hk⟩
    exact (congrArg (Proof Δ) (after a f xs ys i).symm).mpr
      (Proof.replace (atSlot a f xs ys i) (q i)
        ((congrArg (Proof Δ) (before a f xs ys i)).mpr (ih (Nat.le_of_succ_le hk))))

theorem stagesSafe {p : Proof Δ (.eq a (.app f xs))} {q : ∀ i, Proof Δ (.eq (xs i) (ys i))}
    (hp : safe d p) (hq : ∀ i, safe d (q i)) (k : Nat) (hk : k ≤ m) :
    safe d (stages p q k hk) := by
  induction k with
  | zero =>
    change safe d ((congrArg (Proof Δ) (first a f xs ys)).mpr p)
    exact (safeMpr (first a f xs ys) _).mpr hp
  | succ k ih =>
    let i : Fin m := ⟨k,hk⟩
    exact (safeMpr (after a f xs ys i).symm _).mpr
      ⟨hq i,(safeMpr (before a f xs ys i) _).mpr (ih (Nat.le_of_succ_le hk))⟩

theorem safeReplace {p : Proof Δ (.eq a (.app f xs))} {q : ∀ i, Proof Δ (.eq (xs i) (ys i))}
    (hp : safe d p) (hq : ∀ i, safe d (q i)) : safe d (Proof.replaceArgs p q) := by
  exact (safeMpr (last a f xs ys).symm _).mpr (stagesSafe hp hq m (Nat.le_refl _))

end Replacement
end TimeTravelZF.Arithmetic.Certificate.Parameter.Slot
