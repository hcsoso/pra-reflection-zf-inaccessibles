import TimeTravelZF.CertificateFormulaExact

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Context
open Program Stopping Coding Indexed Scan.MP PRLogic
open Aux.Replay.Numeric.Internal (gate)

def step := ifZero.apply₃ X (constNat 2 1)
  (gate (Sentence.valid.apply₂ (lhs X) W) (constNat 2 1) (fetch (rhs X) W))
def valid := scan step
def V (x w : Nat) := valid.eval (two x w)
theorem empty (n : Nat) : V 0 n = 1 := by
  change atKey step 0 n = _
  rw [evalScan]
  change (ifZero.apply₃ X (constNat 2 1) _).eval (env step 0 n) = _
  rw [app₃,eval_ifZero,source,eval_constNat]
  simp only [↓reduceIte]

theorem cons (a g n : Nat) :
    V (node a g) n = if Sentence.V a n = 1 then V g n else 0 := by
  let ρ := env step (node a g) n
  have child : (rhs X).eval ρ = g := by rw [rhsValue,source,sndNode]
  have back : (fetch (rhs X) W).eval ρ = V g n :=
    lookup child (width _ _ _) (fixed _ (right_lt_node _ _))
  change atKey step (node a g) n = _
  rw [evalScan]
  change (ifZero.apply₃ X (constNat 2 1) (gate _ _ _)).eval ρ = _
  rw [app₃,eval_ifZero,Scan.gateValue,back,app₂,lhsValue,source,width,fstNode,eval_constNat]
  simp only [show node a g ≠ 0 from node_ne_nil _ _,↓reduceIte]
  rfl

theorem forward {n : Nat} (Γ : List (Formula n)) : V (context Γ) n = 1 := by
  induction Γ with
  | nil => exact empty _
  | cons A Γ ih => rw [context,cons,Sentence.forward,ih]; rfl

theorem invert (x n : Nat) : V x n = 1 → ∃ Γ : List (Formula n), x = context Γ := by
  induction x using Nat.strongRecOn with
  | ind x ih =>
    intro h
    by_cases z : x = 0
    · exact ⟨[],z⟩
    obtain ⟨a,g,rfl⟩ : ∃ a g, x = node a g := ⟨_,_,fields x z⟩
    rw [cons] at h
    split at h
    next validA =>
      obtain ⟨A,rfl⟩ := Sentence.invert a n validA
      obtain ⟨Γ,rfl⟩ := ih g (right_lt_node _ _) h
      exact ⟨A :: Γ,rfl⟩
    next => contradiction

theorem validIff (x n : Nat) :
    valid.eval (two x n) = 1 ↔ ∃ Γ : List (Formula n), x = context Γ := by
  constructor
  · exact invert x n
  · rintro ⟨Γ,rfl⟩; exact forward Γ

end TimeTravelZF.Arithmetic.Certificate.Context