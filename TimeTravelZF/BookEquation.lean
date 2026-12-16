import TimeTravelZF.BookGuard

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
open Travel Travel.Inputs
variable {Γ : Ctx}

def equality (ok : Proof Δ (holds w (joinCode 6 a b))) :
    Proof Δ (.eq (.binary numberAt w a) (.binary numberAt w b)) := by
  have data := tailEq (Δ := Δ) (.numeral 6) (.binary .pairCode a b)
  have l := (mapOne .leftCode data).eqTrans (pairFields.left _ _)
  have r := (mapOne .rightCode data).eqTrans (pairFields.right _ _)
  exact (mapTwo numberAt (.refl _) l.symmEq).eqTrans
    ((Proof.impElim ok (headEq _ _)).eqTrans (mapTwo numberAt (.refl _) r))

def hypotheses (old : Proof Δ (sound w g)) (same : Builds Δ (Encode.env Γ) g) :
    Equations Δ Γ (frame w) := by
  intro t u hit
  have formEq := Encode.tag 6 (Encode.join (Encode.ident (Δ := Δ) (num t)) (Encode.ident (num u)))
  have member := Archive.Links.memberBridge (Encode.presentAt same hit formEq)
  exact (frameEq _ _).symmEq.eqTrans ((equality (atMember old member)).eqTrans (frameEq _ _))

def checkedValue (old : Proof Δ (sound w g)) (same : Builds Δ (Encode.env Γ) g)
    {t u : Num} {e : Aux.Equation} (ok : e.check Γ t u = true) :
    Proof Δ (.eq (.binary numberAt w (val (num t))) (.binary numberAt w (val (num u)))) :=
  frameCalculation (hypotheses old same) ok

def exclude (old : Proof Δ (sound w g)) (same : Builds Δ (Encode.env Γ) g)
    {t : Num} {e : Aux.Equation} {o m : Nat} (valid : (Tree.nonzero t e).check o m Γ = true) :
    Proof Δ R :=
  impossible (hypotheses old same) valid
end Eval
end TreeScan.Library

end TimeTravelZF.Aux.Replay.Numeric.Internal
