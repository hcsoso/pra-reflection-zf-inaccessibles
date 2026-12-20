import TimeTravelZF.CertificatePolicyStep

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Parameter.ArithmeticRow
open Program PRLogic PRA
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open TreeScan TreeScan.Travel
variable {n m : Nat} {Δ : List (Formula n)} {x y z : Term n} {σ : Fin m → Term n}
variable {u v p : Program m}

def unaryApp (f : Program 1) (h0 : ArithmeticRow Δ (.eq (.app p σ) x)) :
    ArithmeticRow Δ (.eq (.app (f.apply₁ p) σ) (.unary f x)) := by
  refine ⟨unaryComp f p σ h0.raw, ?_⟩
  intro d lt
  unfold unaryComp
  apply Slot.Replacement.safeReplace
  · change ¬ (m = 3 ∧ 1 = d)
    omega
  intro i
  cases i using Fin.cases with
  | zero => exact h0.valid d lt
  | succ i => exact Fin.elim0 i

def binaryApp (f : Program 2) (h0 : ArithmeticRow Δ (.eq (.app p σ) x))
    (h1 : ArithmeticRow Δ (.eq (.app u σ) y)) :
    ArithmeticRow Δ (.eq (.app (f.apply₂ p u) σ) (.binary f x y)) := by
  refine ⟨binaryComp f p u σ h0.raw h1.raw, ?_⟩
  intro d lt
  unfold binaryComp
  apply Slot.Replacement.safeReplace
  · change ¬ (m = 3 ∧ 2 = d)
    omega
  intro i
  cases i using Fin.cases with
  | zero => exact h0.valid d lt
  | succ i =>
    cases i using Fin.cases with
    | zero => exact h1.valid d lt
    | succ i => exact Fin.elim0 i

def ternaryApp (f : Program 3) (h0 : ArithmeticRow Δ (.eq (.app p σ) x))
    (h1 : ArithmeticRow Δ (.eq (.app u σ) y))
    (h2 : ArithmeticRow Δ (.eq (.app v σ) z)) :
    ArithmeticRow Δ (.eq (.app (f.apply₃ p u v) σ) (.ternary f x y z)) := by
  refine ⟨ternaryComp f p u v σ h0.raw h1.raw h2.raw, ?_⟩
  intro d lt
  unfold ternaryComp
  apply Slot.Replacement.safeReplace
  · change ¬ (m = 3 ∧ 3 = d)
    omega
  intro i
  cases i using Fin.cases with
  | zero => exact h0.valid d lt
  | succ i =>
    cases i using Fin.cases with
    | zero => exact h1.valid d lt
    | succ i =>
      cases i using Fin.cases with
      | zero => exact h2.valid d lt
      | succ i => exact Fin.elim0 i

def project (σ : Fin m → Term n) (i : Fin m) :
    ArithmeticRow Δ (.eq (.app (.proj i) σ) (σ i)) :=
  ⟨.equation (.proj i σ),fun _ _ => trivial⟩

def numeral (σ : Fin m → Term n) (i : Nat) :
    ArithmeticRow Δ (.eq (.app (constNat m i) σ) (.numeral i)) := by
  induction i with
  | zero => exact ⟨.equation (.zero σ),fun _ _ => trivial⟩
  | succ i ih => exact unaryApp .succ ih

def evalTerm (σ : Fin 2 → Term n) (t : Term 2) :
    ArithmeticRow Δ (.eq (.app (Inputs.Test.term t) σ) (t.subst σ)) := by
  match t with
  | .var i => exact project σ i
  | .app f args =>
    let ps := fun i => Inputs.Test.term (args i)
    have h (i) : ArithmeticRow Δ (.eq (argumentTerms σ (Inputs.Test.pack ps) i)
        ((args i).subst σ)) := by
      rw [Inputs.Test.unpack]
      exact evalTerm σ (args i)
    refine ⟨Proof.replaceArgs (f := f) (xs := argumentTerms σ (Inputs.Test.pack ps))
      (ys := fun i => (args i).subst σ) (.equation (.comp _ _ σ)) (fun i => (h i).raw), ?_⟩
    intro d lt
    apply Slot.Replacement.safeReplace
    · exact fun e => (by decide : (2 : Nat) ≠ 3) e.1
    · exact fun i => (h i).valid d lt

end TimeTravelZF.Arithmetic.Certificate.Parameter.ArithmeticRow
