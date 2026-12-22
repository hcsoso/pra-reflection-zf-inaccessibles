import TimeTravelZF.CertificateSessionMinimumSeedProposalRelatedInstantiationRaised

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA
variable {n : Nat} {Δ : List (Formula n)}
namespace TreeScan.Travel.Agreement
open Script.Scan Grid Birth Anchor
variable {s N g h x y t a b c d i j r u v z k m p l w f q : Term n}
namespace ProofTree.Path.Retain.Related.Instantiation
open Inputs Inputs.Archive Inputs.Archive.Links ObjectWalk
open Arithmetic.Certificate
open Arithmetic.Certificate.Parameter.ScanTable.LaunchCode.ForEngine.Outer
open Assembly
open Cert (header pointer)
open Cert.Vault.Correspondence (agreement)
set_option maxRecDepth 6500
set_option maxHeartbeats 650000


open Inaccessible.Induction Aux Aux.Replay
open Indexed (W fetch)
open Substitution (lift)
open Target (raw l r)
open RenameCode (branch wrap)
variable {P : Program 3}

namespace Numerals
open Ternary

open Library Library.Partial Lowering
open Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded.Dynamic.Session.PhysicalLaunch.NumberSite.Fabric.Step.Total (Spec)

def replace : Program 3 :=
  let j : Program 3 := .proj 0
  let d : Program 3 := .proj 1
  let b : Program 3 := .proj 2
  let raisedBody := (Ternary.scan (step raiseIndex)).apply₃ b d (.zero 3)
  ifZero.apply₃ (Program.sub.apply₂ d j)
    (ifZero.apply₃ (Program.sub.apply₂ j d) raisedBody (RenameCode.wrap 0 (pred.apply₁ j)))
    (RenameCode.wrap 0 j)

def op := Ternary.scan (step replace)

def near (b : Term n) (h : Proof Δ (upper j d)) :
    Proof Δ (.eq (.ternary replace j d b) (tagTerm 0 j)) := by
  let σ := Scan.inputs j d b
  have l : Proof Δ (.eq (.app (.proj 0) σ) j) := .equation (.proj 0 _)
  have r : Proof Δ (.eq (.app (.proj 1) σ) d) := .equation (.proj 1 _)
  exact takeSucc _ _ _ σ ((binaryComp .sub _ _ σ r l).eqTrans
    (.impElim (zeroCases _) (diffLive (PairRange.strictBound h))))
    (binaryComp .nodeCode _ _ σ (constantAt 0 _) l)

def same (b d : Term n) :
    Proof Δ (.eq (.ternary replace d d b) (raised b d)) := by
  let σ := Scan.inputs d d b
  have l : Proof Δ (.eq (.app (.proj 0) σ) d) := .equation (.proj 0 _)
  have r : Proof Δ (.eq (.app (.proj 1) σ) d) := .equation (.proj 1 _)
  have e := Commute.boundZero (Δ := Δ) (withinSelf d)
  exact takeZero _ _ _ σ ((binaryComp .sub _ _ σ r l).eqTrans e)
    (takeZero _ _ _ σ ((binaryComp .sub _ _ σ l r).eqTrans e)
      (ternaryComp (Ternary.scan (step raiseIndex)) _ _ _ σ (.equation (.proj 2 _)) r
        (.equation (.zero _))))

def far (b : Term n) (h : Proof Δ (upper d j)) :
    Proof Δ (.eq (.ternary replace j d b) (tagTerm 0 (.unary .pred j))) := by
  let σ := Scan.inputs j d b
  have l : Proof Δ (.eq (.app (.proj 0) σ) j) := .equation (.proj 0 _)
  have r : Proof Δ (.eq (.app (.proj 1) σ) d) := .equation (.proj 1 _)
  have lt := PairRange.strictBound h
  have le := extendBound lt (withinNext (withinSelf _))
  exact takeZero _ _ _ σ ((binaryComp .sub _ _ σ r l).eqTrans (Commute.boundZero le))
    (takeSucc _ _ _ σ ((binaryComp .sub _ _ σ l r).eqTrans (.impElim (zeroCases _) (diffLive lt)))
      (binaryComp .nodeCode _ _ σ (constantAt 0 _) (unaryComp .pred _ σ l)))
end Numerals


end ProofTree.Path.Retain.Related.Instantiation
end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
