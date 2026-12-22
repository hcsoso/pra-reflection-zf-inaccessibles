import TimeTravelZF.CertificateSessionMinimumSeedScannerPhysical
import TimeTravelZF.CertificateSessionMinimumSeedScannerOldRead
set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Uniform.Fields.SeedScanner
open Program Stopping PRLogic PRA Scan Assembly Coding Parameter
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open Inaccessible.Induction Inaccessible.Induction.Provenance
open Pattern (Slots Matches eval up)
open Template.Standard (Admissible)
open ClaimCode.Path.ArithmeticRead (direct directValid)
open SeedInput
variable {n m r : Nat} {Δ : List (Formula n)}
set_option maxRecDepth 9000
set_option maxHeartbeats 160000

open Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded
open TreeScan (provesAt cutCell push deniedCtx cutRule)
open Script.Scan (nonzeroTerm liveEq)
open ScanTable
open Template (Row)
open Dynamic.Session.UnaryRead (evaluate)
namespace Initial
variable {S : Slot 2} {q : Program 3} {a b g l t x : Term n}

open TreeScan.Travel.Agreement
open Transfer
open RootCut (four)
variable {Γ : List (Formula 2)} {W G A B C D P T Z L R X : Term 2}

variable (z : Fields) (k : Nat) (u : Term 2)

def sourceEq : Proof hypotheses (.eq (Uniform.source k) (expected k u)) := by
  let σ := Scan.slots (.var (n := 2) 0) (.var 1)
  have z := (constantAt (Coding.node 0 0) σ (Δ := hypotheses)).eqTrans (nodeNumeral 0 0)
  have e : Proof hypotheses (.eq (.app (RootCut.targetFor (program .conclusionAt) Target.numerals Target.tuple) σ)
      RootCut.target) := .refl _
  have unit : Proof hypotheses (.eq (.app (constNat 2 TI.unitCode) σ) Cut.unitCode) :=
    (constantAt _ _).eqTrans (AnswerCode.exprEq (Term.one (n := 0)))
  exact wrapAt 1 (pairAt (binaryAt (program (Inaccessible.Theory.check k)) z e) unit)

def project (ctx : Proof Γ (envOk W G)) (h : Proof Γ (expression W X)) :
    Row Γ W G (equals (Pattern.expr (fun _ : Fin 1 => X) (.unary (.proj 0) (.var 0))) X) :=
  Template.Standard.applyFixed (directValid (xs := fun _ : Fin 1 => X) (fun _ => h))
    (ClaimCode.Path.fromEnv ctx)
    (show Proof [] (Formula.eq (.app (.proj 0) (Term.var (n := 1))) (.var 0)) from .equation (.proj 0 _))

def treeEq (hz : z.symbol = guardedRoot k u) (ctx : Proof hypotheses (envOk width G)) :
    Row hypotheses width G (equals (z.physicalSlots k 0 12) (Pattern.expr (inputs k u) (branch k))) := by
  have v : Proof hypotheses (expression width (RootCode.root width (guardedRoot k u) 0)) :=
    moveExpr (inputEq k u 0) (RootCode.applyOk (rootOk k u) 0)
  have p := project ctx v
  have r := receipt k u ctx
  have a := Pattern.exprProof (fun _ : Fin 1 => RootCode.root width (guardedRoot k u) 0)
    (fun _ => v) (.unary (.proj 0) (.var 0))
  have e := Root.chain ctx a v (Pattern.exprProof _ (valid k u) (branch k)) p r
  change Row hypotheses width G (equals
    (Pattern.expr (fun _ : Fin 1 => RootCode.root width z.symbol 0) (.unary (.proj 0) (.var 0))) _)
  rw [hz]
  exact e
end Initial
end TimeTravelZF.Arithmetic.Certificate.Uniform.Fields.SeedScanner
