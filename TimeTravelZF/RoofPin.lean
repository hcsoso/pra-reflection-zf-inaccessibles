import TimeTravelZF.RoofStable

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}


namespace TreeScan.Travel.Birth
open Script.Scan Grid
variable {s N g h x y t a b c d i j r u v : Term n}

variable {k : Term n}

def pinGuard (s y z : Term n) := Formula.imp (nonzeroTerm z)
  (boundedEdge s y (.unary .pred z))

def guardAfter (N x k : Term n) (e : Proof Δ (.eq (pin (output N s x k)) t))
    (ok : Proof Δ (pinGuard s y t)) : Proof Δ (permits (output N s x k) y) := by
  have rule : Proof Δ (.imp (nonzeroTerm (pin (output N s x k)))
      (mem (below (output N s x k)) (pair y (.unary .pred (pin (output N s x k)))))) := by
    let Γ := nonzeroTerm (pin (output N s x k)) :: Δ
    have live : Proof Γ (nonzeroTerm (pin (output N s x k))) := .logical (.premise .zero)
    have hit := Proof.impElim (PRA.under _ ok) (liveEq (PRA.under _ e) live)
    have kept := stable N x k hit
    exact .impIntro ((mapTwo Lists.member (.refl _) (mapTwo .pairCode (.refl y)
      (mapOne .pred (PRA.under _ e)))).eqTrans (.conjRight (.conjRight kept)))
  exact .impIntro (PRA.under _ rule)

def pinnedNext (pos : Proof Δ (nonzeroTerm k))
    (base : Proof Δ (Internal.lower (count s) (.unary .succ y)))
    (budget : Proof Δ (Internal.lower (amount (output N s x k)) .one))
    (e : Proof Δ (.eq (pin (output N s x k)) t))
    (ok : Proof Δ (pinGuard s y t)) : DrawReady Δ (output N s x k) y :=
  ⟨outputBase N x k base,outputCeiling N x pos base,positiveOf budget,guardAfter N x k e ok⟩

def pinnedDecrement (N x : Term n) (pos : Proof Δ (nonzeroTerm k))
    (base : Proof Δ (Internal.lower (count s) (.unary .succ y)))
    (room : Proof Δ (Internal.lower (amount s) (.unary .succ .one)))
    (ok : Proof Δ (pinGuard s y (pin s))) : DrawReady Δ (output N s x k) y := by
  have e := decrement N x k (notLast room)
  exact pinnedNext pos base (replaceBound ((mapOne .leftCode e).eqTrans
    (pairFields.left _ _)).symmEq (.refl _) (predLower room))
    ((mapOne .rightCode e).eqTrans (pairFields.right _ _)) ok

def pinnedReset (pos : Proof Δ (nonzeroTerm k))
    (one : Proof Δ (.eq (amount s) .one)) (room : Proof Δ (Internal.lower N .one))
    (h : Proof Δ (boundedEdge s y x)) : DrawReady Δ (output N s x k) y := by
  have e := reset N x k one
  have live := stable N x k h
  have pinEq := ((mapOne .rightCode e).eqTrans (pairFields.right _ _))
  have ptr := (mapOne .pred pinEq).eqTrans (predSucc x)
  have hit := (mapTwo Lists.member (.refl _) (mapTwo .pairCode (.refl y) ptr)).eqTrans
    (Proof.conjRight (Proof.conjRight live))
  exact ⟨.conjLeft live,outputCeiling N x pos (.conjLeft h),
    liveEq ((mapOne .leftCode e).eqTrans (pairFields.left _ _)).symmEq (positiveOf room),
    .impIntro (.impIntro (PRA.under _ (PRA.under _ hit)))⟩

end TreeScan.Travel.Birth

end TimeTravelZF.Aux.Replay.Numeric.Internal
