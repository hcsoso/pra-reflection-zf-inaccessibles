import TimeTravelZF.CertificatePackedChild

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.PathFold
open Program PRLogic PRA Scan Assembly
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open TreeScan.Travel (pair fst snd)
open TreeScan.Travel.Inputs (Test.correct)
open TreeScan.Travel.Agreement.ProofTree
variable {n : Nat} {Δ : List (Formula n)} {H r d p a b x y z i : Term n}



open PRA.Specialize (closed termComp formulaComp)
open TreeScan.Travel.Inputs
namespace Packed
variable {c t : Term n}

open Template (HistoryRow)
open HistoryInduction (Language)


/-- Branch on a numerical test while synthesizing a single code for both derivations. -/
def selectRow {L : Language} {w g goal : Term n} (j k : Term n)
    (exhaust : Proof Δ (.imp (Formula.eq j .zero).neg (.eq j (.unary .succ k))))
    (yes : HistoryRow L (.eq j .zero :: Δ) w g goal)
    (no : HistoryRow L (.eq j (.unary .succ k) :: Δ) w g goal) :
    HistoryRow L Δ w g goal := by
  refine ⟨.ternary .ifZero j yes.code no.code,casesOf exhaust ?_ ?_⟩
  · have e : Proof (.eq j .zero :: Δ) (.eq j .zero) := assumeEq
    have r := (mapThree .ifZero e (.refl yes.code) (.refl no.code)).eqTrans (zeroBranch _ _)
    exact (mapOne (course (Scan.step (rules L).scanner)) r).eqTrans yes.check
  · have e : Proof (.eq j (.unary .succ k) :: Δ) (.eq j (.unary .succ k)) := assumeEq
    have r := (mapThree .ifZero e (.refl yes.code) (.refl no.code)).eqTrans (succBranch _ _ _)
    exact (mapOne (course (Scan.step (rules L).scanner)) r).eqTrans no.check

end Packed
end TimeTravelZF.Arithmetic.Certificate.PathFold
