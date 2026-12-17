import TimeTravelZF.CounterExactStep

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


namespace Reindex
variable {σ τ : Nat → Nat} {k : Nat}

/-- Parameter labels for numerals and bound object variables occupy
different namespaces. Only the second map changes at a binder. -/
def act (τ σ : Nat → Nat) : Pattern → Pattern
  | .eq i j => .eq (σ i) (σ j)
  | .mem i j => .mem (σ i) (σ j)
  | .value i j => .value (τ i) (σ j)
  | .neg a => .neg (act τ σ a)
  | .conj a b => .conj (act τ σ a) (act τ σ b)
  | .ex a => .ex (act τ (ZF.up σ) a)

def Fits (σ : Nat → Nat) (m k : Nat) := ∀ i, i < m → σ i < k

theorem Fits.up (f : Fits σ m k) : Fits (ZF.up σ) (m+1) (k+1) := by
  intro i h
  cases i with
  | zero => exact Nat.zero_lt_succ k
  | succ i => exact Nat.succ_lt_succ (f i (Nat.lt_of_succ_lt_succ h))

theorem bounded (τ : Nat → Nat) (f : Fits σ m k) (h : A.width ≤ m) :
    (act τ σ A).width ≤ k := by
  induction A generalizing m k σ with
  | eq i j | mem i j =>
    simp only [act,Pattern.width] at h ⊢
    have := f i (by omega)
    have := f j (by omega)
    omega
  | value i j => exact f j h
  | neg a ih => exact ih f h
  | conj a b ia ib =>
    exact Nat.max_le.mpr ⟨ia f (Nat.max_le.mp h).1,ib f (Nat.max_le.mp h).2⟩
  | ex a ih =>
    simp only [act,Pattern.width] at h ⊢
    have := ih f.up (by omega)
    omega

theorem onPure (τ : Nat → Nat) (a : ZF.Formula) (h : a.Scoped m)
    (e : ∀ i, i < m → σ i = i) :
    act τ σ (Pattern.ofZF a) = Pattern.ofZF a := by
  induction a generalizing σ m with
  | eq i j | mem i j =>
    simp only [ZF.Formula.Scoped,ZF.Formula.freeBound] at h
    simp only [Pattern.ofZF,act,e i (by omega),e j (by omega)]
  | neg a ih => exact congrArg Pattern.neg (ih h e)
  | conj a b ia ib =>
    rw [Pattern.ofZF,act,ia (Nat.max_le.mp h).1 e,ib (Nat.max_le.mp h).2 e]
  | ex a ih =>
    rw [Pattern.ofZF,act]
    congr 1
    refine ih (m := m+1) ?_ ?_
    · simp only [ZF.Formula.Scoped,ZF.Formula.freeBound] at h ⊢
      omega
    intro i hi
    cases i with
    | zero => rfl
    | succ i => exact congrArg Nat.succ (e i (Nat.lt_of_succ_lt_succ hi))

theorem commute (τ : Nat → Nat) (A : Pattern) (a b c d : Nat → Nat)
    (h : ∀ i, a (b i) = c (d i)) :
    act τ a (A.rename b) = (act τ d A).rename c := by
  induction A generalizing a b c d with
  | ex A ih =>
    rw [Pattern.rename,act,act,Pattern.rename]
    congr 1
    apply ih
    intro i
    cases i with
    | zero => rfl
    | succ i => exact congrArg Nat.succ (h i)
  | _ => simp only [act,Pattern.rename, *]

theorem plug (τ σ : Nat → Nat) (A : Pattern) (i : Nat) :
    act τ σ (A.plug i) = (act τ (ZF.up σ) A).plug (σ i) :=
  commute _ _ _ _ _ _ (fun j => by cases j <;> rfl)

theorem lift (τ σ : Nat → Nat) (Γ : List Pattern) :
    (Γ.map Pattern.lift).map (act τ (ZF.up σ)) = (Γ.map (act τ σ)).map Pattern.lift := by
  rw [List.map_map,List.map_map]
  exact congrArg (fun f => Γ.map f) (funext (fun a =>
    commute τ a (ZF.up σ) Nat.succ Nat.succ σ (fun _ => rfl)))

theorem image (τ σ : Nat → Nat) (h : A ∈ Γ) : act τ σ A ∈ Γ.map (act τ σ) :=
  List.mem_map_of_mem h

def transport {m k : Nat} {Γ : List Pattern} (h : Derives m Γ) (τ σ : Nat → Nat)
    (f : Fits σ m k) : Derives k (Γ.map (act τ σ)) := by
  match h with
  | .clash A y no => exact .clash _ (image τ σ y) (image τ σ no)
  | .refl i no => exact .refl (σ i) (image τ σ no)
  | .replace i j A sc eq pos no =>
    refine .replace (σ i) (σ j) (act τ (ZF.up σ) A) (bounded τ f.up sc) (image τ σ eq) ?_ ?_
    · rw [← plug]; exact image τ σ pos
    · rw [← plug]; exact image τ σ no
  | .ax I ok no =>
    have e := onPure (σ := σ) τ I.formula (ZF.AxiomInstance.scoped_formula ok)
      (fun i hi => False.elim (Nat.not_lt_zero i hi))
    refine .ax I ok ?_
    rw [← e]
    exact image τ σ no
  | .arbitrary s =>
    refine .arbitrary ?_
    rw [← lift]; exact transport s τ _ f.up
  | .unpack A B y s => exact .unpack _ _ (image τ σ y) (transport s τ _ f)
  | .split A B no l r =>
    exact .split (act τ σ A) (act τ σ B) (image τ σ no)
      (transport l τ _ f) (transport r τ _ f)
  | .witness A y s =>
    refine .witness (act τ (ZF.up σ) A) (image τ σ y) ?_
    rw [← lift]; exact transport s τ _ f.up
  | .instanceAt A i hi no s =>
    refine .instanceAt (act τ (ZF.up σ) A) (σ i) (f _ hi) (image τ σ no) ?_
    rw [← plug]; exact transport s τ _ f
  | .doubleNeg A no s => exact .doubleNeg (act τ σ A) (image τ σ no) (transport s τ _ f)
  | .cut A sc l r => exact .cut _ (bounded τ f sc) (transport l τ _ f) (transport r τ _ f)
termination_by structural h

end Reindex
end Graph

end Evaluation

end Script.Counter
end TimeTravelZF.Aux.Replay.Numeric.Internal
