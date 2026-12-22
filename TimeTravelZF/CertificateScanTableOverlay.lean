import TimeTravelZF.CertificateScanTableGate

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Parameter.ScanTable
open Program PRLogic PRA
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open TreeScan TreeScan.Travel
variable {n : Nat} {Δ : List (Formula n)} {slot : Slot 2}
variable {i j x y z : Term n}
set_option maxHeartbeats 600000
set_option pp.maxSteps 330

open Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded
open Dynamic.Session.UnaryRead (gateResult evaluate live)
open Script.Scan
variable {q : Program 3} {g : Term n}

open Dynamic.Session.Prune (branch negative)
open Inaccessible.Induction.Transfer.Index (legacy)
variable {a b outer : Program 3}

def overlay (q a : Program 3) := eitherP (legacy q) a

def promote (space : Space slot) (a : Program 3)
    (h : Procedure slot Δ (TreeScan.provesAt q x g)) :
    Procedure slot Δ (TreeScan.provesAt (overlay q a) x g) := by
  have gt := space.wide
  have r := (dataAt (Δ := Δ) space x g (.unary (TreeScan.scan q) x)).conjLeft.impElim
    (.chainEq gt (.small gt (evaluate q x g).symmEq) h)
  have u := Procedure.chainEq gt (.small gt (legacyRow q (overlay q a) x)) r.conjRight
  have e := openScan space (overlay q a) x (live gt q x g h)
  refine enterScan gt r.conjLeft (.chainEq gt e (.chainEq gt
    (.small gt (branch (legacy q) a (overlay q a) x)) ?_))
  exact (switchAt gt _ _).conjLeft.impElim u

def descend (space : Space slot)
    (off : Procedure slot Δ (TreeScan.enabled a (overlay q a) x g).neg)
    (hit : Procedure slot Δ (TreeScan.provesAt (overlay q a) x g)) :
    Procedure slot Δ (TreeScan.provesAt q x g) :=
  inherited space.wide (leftBranch space.wide off (root space hit))

/-- Each table is tested with the child values of its own scan. -/
def unroll (space : Space slot)
    (upper : Procedure slot Δ (TreeScan.enabled b (overlay (overlay q a) b) x g).neg)
    (lower : Procedure slot Δ (TreeScan.enabled a (overlay q a) x g).neg)
    (hit : Procedure slot Δ (TreeScan.enabled (overlay (overlay q a) b) (overlay (overlay q a) b) x g)) :
    Procedure slot Δ (TreeScan.enabled q q x g) :=
  root space (descend space lower (inherited space.wide (leftBranch space.wide upper hit)))

def returnChild (space : Space slot) (a b : Program 3)
    (child : Procedure slot Δ (TreeScan.provesAt q x g)) :
    Procedure slot Δ (TreeScan.provesAt (overlay (overlay q a) b) x g) :=
  promote space b (promote space a child)

end TimeTravelZF.Arithmetic.Certificate.Parameter.ScanTable
