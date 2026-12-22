import TimeTravelZF.CertificateSessionMinimumSeedDenotationFormula

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.SeedDenotation
open Program PRLogic PRA Scan Scan.MP
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open Aux.Replay.Numeric.Internal.TreeScan.Travel.Agreement hiding project
open Assembly
open Indexed (X W fetch scan)
open Translation (split leftAt rightAt fromLeft fromRight fromTail fromDeeper)
open DenialCode (termP atomP formP)
variable {n : Nat} {Δ : List (Formula n)}
variable {w v z x y a b d m i : Term n}
set_option maxHeartbeats 1000000

open Inaccessible.Induction
open DenialCode (termStep)
open SourceProgram.Checked (taggedAt)

def zeroEq (d : Term n) :
    Proof Δ (.eq (arithmetic (cons .one .zero) d) (tag 1 (.numeral Base.Equations.literal))) := by
  refine (unfoldAt termStep _ d).eqTrans (branchSkip (i := 0) (j := 1) (by decide) _ (branchHit _ 1 ?_))
  exact tagEq 1 (constantAt _ _)

def succEq (x d : Term n) :
    Proof Δ (.eq (arithmetic (cons (.numeral 2) x) d) (tag 2 (arithmetic x d))) := by
  refine (unfoldAt termStep _ d).eqTrans (branchSkip (i := 0) (j := 2) (by decide) _
    (branchSkip (i := 1) (by decide) _ (branchHit _ 2 ?_)))
  exact tagEq 2 (fromTail termStep (.numeral 2) x d)

def addEq (x y d : Term n) :
    Proof Δ (.eq (arithmetic (split (.numeral 3) x y) d)
      (tag 3 (pair (arithmetic x d) (arithmetic y d)))) := by
  let i := Term.numeral (n := n) 3
  refine (unfoldAt termStep _ d).eqTrans (branchSkip (i := 0) (j := 3) (by decide) _
    (branchSkip (i := 1) (by decide) _ (branchSkip (i := 2) (by decide) _
      (branchHit _ 3 ?_))))
  exact tagEq 3 (pairEq (fromLeft termStep i x y d) (fromRight termStep i x y d))

def mulEq (x y d : Term n) :
    Proof Δ (.eq (arithmetic (split (.numeral 4) x y) d)
      (tag 4 (pair (arithmetic x d) (arithmetic y d)))) := by
  let i := Term.numeral (n := n) 4
  refine (unfoldAt termStep _ d).eqTrans (branchSkip (i := 0) (j := 4) (by decide) _
    (branchSkip (i := 1) (by decide) _ (branchSkip (i := 2) (by decide) _
      (branchSkip (i := 3) (by decide) _ ?_))))
  exact tagEq 4 (pairEq (fromLeft termStep i x y d) (fromRight termStep i x y d))


end TimeTravelZF.Arithmetic.Certificate.SeedDenotation
