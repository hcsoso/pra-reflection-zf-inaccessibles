import TimeTravelZF.BookAccess

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}


namespace TreeScan.Library
open Script.Scan Lowering
variable {x g l r : Term n} {R : Formula n}
namespace Eval
open Source.Quote Library.Encode
variable {w a b c d : Term n}
def interpret (ρ : Nat → Term n) : Num → Term n
  | .var i => ρ i
  | .zero => .zero
  | .succ t => .unary .succ (interpret ρ t)
  | .add t u => .binary .add (interpret ρ t) (interpret ρ u)
  | .mul t u => .binary .mul (interpret ρ t) (interpret ρ u)

def Equations (Δ : List (Formula n)) (Γ : Ctx) (ρ : Nat → Term n) :=
  ∀ a b, F.numEq a b ∈ Γ → Proof Δ (.eq (interpret ρ a) (interpret ρ b))

variable {Γ : Ctx} {ρ : Nat → Term n}

def derive (ok : Equations Δ Γ ρ) {t u : Num} (e : Calculation Γ t u) :
    Proof Δ (.eq (interpret ρ t) (interpret ρ u)) := by
  match e with
  | .hyp h => exact ok _ _ h
  | .refl _ => exact .refl _
  | .symm d => exact (derive ok d).symmEq
  | .trans l r => exact (derive ok l).eqTrans (derive ok r)
  | .succ d => exact mapOne .succ (derive ok d)
  | .inject d =>
    exact (predSucc _).symmEq.eqTrans ((mapOne .pred (derive ok d)).eqTrans (predSucc _))
  | .add l r => exact mapTwo .add (derive ok l) (derive ok r)
  | .mul l r => exact mapTwo .mul (derive ok l) (derive ok r)
  | .addZero _ => exact addZero _
  | .addSucc _ _ => exact addSucc _ _
  | .mulZero _ => exact mulZero _
  | .mulSucc _ _ => exact mulSucc _ _
termination_by structural e

def equation (ok : Equations Δ Γ ρ) {t u : Num} {e : Aux.Equation}
    (valid : e.check Γ t u = true) : Proof Δ (.eq (interpret ρ t) (interpret ρ u)) :=
  derive ok (e.restore valid)

def impossible (ok : Equations Δ Γ ρ) {t : Num} {e : Aux.Equation} {o m : Nat}
    (valid : (Tree.nonzero t e).check o m Γ = true) : Proof Δ R := by
  rw [Tree.check] at valid
  exact .absurd (.impElim (.succNotZero _) (equation ok valid))
end Eval
end TreeScan.Library

end TimeTravelZF.Aux.Replay.Numeric.Internal
