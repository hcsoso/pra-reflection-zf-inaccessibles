import TimeTravelZF.CertificateSessionMinimumMajorantStack
import TimeTravelZF.CertificateParameterReplacement
import TimeTravelZF.CertificateCompileTerm

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Majorant.Raw
open Coding Program Stopping PRLogic PRA Parameter
open Aux.Replay.Numeric.Internal.TreeScan.Travel.Inputs
variable {n m k b : Nat} {Δ : List (Formula n)}
variable {f : Program m} {xs ys : Fin m → Term n} {a : Term n}

theorem mpr {A B : Formula n} (e : A = B) (p : Proof Δ B) :
    arithmetic ((congrArg (Proof Δ) e).mpr p) = arithmetic p := by cases e; rfl

theorem cast {A B : Formula n} (e : A = B) (p : Proof Δ B) (u : Proof Δ A = Proof Δ B) :
    arithmetic (u.mpr p) = arithmetic p := by cases e; rfl

theorem vec {v : Fin m → Nat} {w : Fin m → Nat}
    (h : ∀ i, Covers b (v i) (w i)) : Covers b (vector v) (vector w) := by
  induction m with
  | zero => exact .fixed 0
  | succ m ih => exact .join (h 0) (ih (fun i => h i.succ))

theorem rename (t : Term n) (u : Fin n → Fin k) (hk : k ≤ b) :
    Covers b (term t) (term (t.rename u)) := by
  induction t with
  | var i => exact .join (.fixed 0) (.small (Nat.le_trans (Nat.le_of_lt (u i).isLt) hk))
  | app f xs ih => exact .join (.fixed 1) (.join (.fixed _) (.join (.fixed _) (vec ih)))

theorem subst (t : Term m) (h : ∀ i, term (xs i) ≤ b) :
    Covers b (term t) (term (t.subst xs)) := by
  induction t with
  | var i => exact .small (h i)
  | app f xs ih => exact .join (.fixed 1) (.join (.fixed _) (.join (.fixed _) (vec ih)))

theorem vectorBound (x : Fin m → Nat) (h : ∀ i, x i ≤ b) :
    vector x ≤ square.iter m b := by
  induction m with
  | zero => exact Nat.zero_le _
  | succ m ih =>
    rw [vector,Bound.iter]
    exact Majorant.below (Nat.le_trans (h 0) (square.iterGrow ..)) (ih _ (fun i => h i.succ))

theorem component (x : Fin m → Nat) (i : Fin m) : x i < vector x := by
  induction m with
  | zero => exact Fin.elim0 i
  | succ m ih =>
    rw [vector]
    exact Fin.cases left (fun j => Nat.lt_trans (ih (fun i => x i.succ) j) right) i

def twice := square.after square
def appCost := square.after (twice.after tree)

theorem app (hm : m ≤ b) (one : 1 ≤ b) (hf : program f ≤ b) (hx : ∀ i, term (xs i) ≤ b) :
    term (.app f xs) ≤ appCost.run b := by
  have h₁ := tree.grow b
  have h₂ := (square.after tree).grow b
  have h₃ := (twice.after tree).grow b
  exact Majorant.below (Nat.le_trans one h₃) (Majorant.below (Nat.le_trans hm h₂)
    (Majorant.below (Nat.le_trans hf h₁)
      (Nat.le_trans (vectorBound (fun i => term (xs i)) hx) (square.iterLe hm b))))

theorem eq {x y : Term n} (one : 1 ≤ b) (hx : term x ≤ b) (hy : term y ≤ b) :
    formula (.eq x y) ≤ twice.run b :=
  Majorant.below (Nat.le_trans one (square.grow b)) (Majorant.below hx hy)

def header := square.after twice

theorem annotatedBound {A : Formula n} {j u : Nat}
    (hn : n ≤ b) (hc : context Δ ≤ b) (ha : formula A ≤ b)
    (hj : j ≤ b) (hu : u ≤ b) :
    annotated Δ A j u ≤ header.run b :=
  Majorant.below (Majorant.below (Nat.le_trans hn (square.grow b)) (Majorant.below hc ha))
    (Nat.le_trans (Majorant.below hj hu) (square.grow _))

open Slot.Replacement

structure InputsAt (b : Nat) (Δ : List (Formula n)) (a : Term n)
    (f : Program m) (xs ys : Fin m → Term n) : Prop where
  tag : 18 ≤ b
  vars : n+1 ≤ b
  length : m ≤ b
  contextLe : context Δ ≤ b
  start : term a ≤ b
  head : program f ≤ b
  first : ∀ i, term (xs i) ≤ b
  last : ∀ i, term (ys i) ≤ b

namespace InputsAt
variable (h : InputsAt b Δ a f xs ys)
include h

theorem weaken (le : b ≤ k) : InputsAt k Δ a f xs ys where
  tag := Nat.le_trans h.tag le
  vars := Nat.le_trans h.vars le
  length := Nat.le_trans h.length le
  contextLe := Nat.le_trans h.contextLe le
  start := Nat.le_trans h.start le
  head := Nat.le_trans h.head le
  first i := Nat.le_trans (h.first i) le
  last i := Nat.le_trans (h.last i) le

theorem prefixAt (k : Nat) (i : Fin m) : term (prefixArgs xs ys k i) ≤ b := by
  unfold prefixArgs
  split
  · exact h.last i
  · exact h.first i

theorem partAt (k : Nat) :
    formula (part a f xs ys k) ≤ (twice.after appCost).run b := by
  have one := Nat.le_trans (by decide : 1 ≤ 18) h.tag
  exact Raw.eq (Nat.le_trans one (appCost.grow _)) (Nat.le_trans h.start (appCost.grow _))
    (app h.length one h.head (h.prefixAt k))

def matrixCost := twice.after (appCost.after tree)

theorem matrix (i : Fin m) :
    formula (atSlot a f xs ys i) ≤ matrixCost.run b := by
  have one := Nat.le_trans (by decide : 1 ≤ 18) h.tag
  have z := h.weaken (tree.grow _)
  have l := (rename a Fin.succ h.vars).le h.start
  refine Raw.eq (Nat.le_trans one ((appCost.after tree).grow _))
    (Nat.le_trans l (appCost.grow _)) (app z.length (Nat.le_trans one (tree.grow _)) z.head ?_)
  intro j
  split
  · exact Nat.le_trans (show node 0 0 ≤ 18 by decide) z.tag
  · exact (rename _ Fin.succ h.vars).le (h.prefixAt _ _)


def localCost := (header.after twice).after (matrixCost.sup (twice.after appCost))

omit h in
theorem stepRaw {Γ : List (Formula n)} {F : Formula n} {a x y : Nat}
    (hn : n ≤ b) (hc : context Γ ≤ b) (hj : 14 ≤ b)
    (hf : formula F ≤ b) (ha : a ≤ b) (hx : x ≤ b) (hy : y ≤ b) :
    annotated Γ F 14 (node a (node x y)) ≤ (header.after twice).run b := by
  have le := twice.grow b
  exact annotatedBound (Nat.le_trans hn le) (Nat.le_trans hc le)
    (Nat.le_trans hf le) (Nat.le_trans hj le)
    (Majorant.below (Nat.le_trans ha (square.grow _)) (Majorant.below hx hy))

omit h in
theorem boundL (u v : Bound) (b : Nat) : u.run b ≤ (u.sup v).run b := Nat.le_max_left ..
omit h in
theorem boundR (u v : Bound) (b : Nat) : v.run b ≤ (u.sup v).run b := Nat.le_max_right ..

theorem stepAt (i : Fin m) {x y : Nat} (hx : x ≤ b) (hy : y ≤ b) :
    annotated Δ (part a f xs ys (i.val+1)) 14
      (node (formula (atSlot a f xs ys i)) (node x y)) ≤ localCost.run b := by
  let l := matrixCost.sup (twice.after appCost)
  have grow := l.grow b
  have z := h.weaken grow
  have u : formula (atSlot a f xs ys i) ≤ l.run b :=
    Nat.le_trans (h.matrix i) (boundL matrixCost (twice.after appCost) b)
  have v : formula (part a f xs ys (i.val+1)) ≤ l.run b :=
    Nat.le_trans (h.partAt (i.val+1)) (boundR matrixCost (twice.after appCost) b)
  exact stepRaw (Γ := Δ) (F := part a f xs ys (i.val+1)) (b := l.run b)
    (a := formula (atSlot a f xs ys i)) (Nat.le_trans (Nat.le_succ _) z.vars) z.contextLe
    (Nat.le_trans (by decide : 14 ≤ 18) z.tag) v u (Nat.le_trans hx grow) (Nat.le_trans hy grow)

variable {p : Proof Δ (.eq a (.app f xs))} {q : ∀ i, Proof Δ (.eq (xs i) (ys i))}
theorem stagesBound (hp : arithmetic p ≤ b) (hq : ∀ i, arithmetic (q i) ≤ b)
    (k : Nat) (hk : k ≤ m) :
    arithmetic (stages p q k hk) ≤ localCost.iter k b := by
  induction k with
  | zero =>
    change arithmetic ((congrArg (Proof Δ) (Slot.Replacement.first a f xs ys)).mpr p) ≤ b
    rw [mpr (Slot.Replacement.first a f xs ys)]
    exact hp
  | succ k ih =>
    let i : Fin m := ⟨k,hk⟩
    have e (v : Proof Δ (part a f xs ys k)) :
        arithmetic ((congrArg (Proof Δ) (Slot.Replacement.after a f xs ys i).symm).mpr
          (Proof.replace (atSlot a f xs ys i) (q i)
            ((congrArg (Proof Δ) (before a f xs ys i)).mpr v))) =
        annotated Δ (part a f xs ys (i.val+1)) 14
          (node (formula (atSlot a f xs ys i)) (node (arithmetic (q i)) (arithmetic v))) := by
      rw [mpr (Slot.Replacement.after a f xs ys i).symm,arithmetic,mpr (before a f xs ys i),Slot.Replacement.after]
    have le := localCost.iterGrow k b
    exact Nat.le_trans (Nat.le_of_eq (e (stages p q k (Nat.le_of_succ_le hk))))
      ((h.weaken le).stepAt i (Nat.le_trans (hq i) le) (ih (Nat.le_of_succ_le hk)))

def replaceCost := localCost.repeatAt .same .same

theorem replace (hp : arithmetic p ≤ b) (hq : ∀ i, arithmetic (q i) ≤ b) :
    arithmetic (Proof.replaceArgs p q) ≤ replaceCost.run b := by
  have e := mpr (Δ := Δ) (Slot.Replacement.last a f xs ys).symm (stages p q m (Nat.le_refl _))
  exact Nat.le_trans (Nat.le_of_eq e)
    (Nat.le_trans (h.stagesBound hp hq m (Nat.le_refl _)) (localCost.iterLe h.length _))

end InputsAt
end TimeTravelZF.Arithmetic.Certificate.Majorant.Raw
