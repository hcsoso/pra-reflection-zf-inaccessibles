import TimeTravelZF.CertificateLiftFormula

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate
open Program PRLogic PRA Scan Assembly
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
variable {n : Nat} {Δ : List (Formula n)} {w a : Term n}

namespace Template

def repeatWell (h : Proof Δ (well w a)) (d : Nat) :
    Proof Δ (well (Pattern.width w d) (Nat.repeat raisedGoal d a)) := by
  match d with
  | 0 => exact h
  | d+1 => exact Lifting.weaken (repeatWell h d)

def Ambient.push (G : Ambient Δ w) (h : Proof Δ (well w a)) : Ambient Δ w where
  tail d := cons (Nat.repeat raisedGoal d a) (G.tail d)
  valid d := extendEnv (repeatWell h d) (G.valid d)
  shift d := (extendShift _ _).eqTrans (mapTwo .nodeCode (.refl _) (G.shift d))

end Template

namespace Uniform
def ambient (k : Nat) : Template.Ambient hypotheses width :=
  ((Template.Ambient.empty hypotheses width).push (sourceOk k)).push (negOk checkedConclusion)

def headerBudget (k : Nat) (z : Fields) (s t : Term 2) :
    Template.Row hypotheses width (assumptions k)
      (equals (Pattern.expr (Template.Root.pair k width z.symbol 0) (Template.Root.headerPrice k))
        (successorCode (z.plan k s t).budget)) :=
  Template.Root.price k z.symbol (ambient k)

end Uniform
end TimeTravelZF.Arithmetic.Certificate
