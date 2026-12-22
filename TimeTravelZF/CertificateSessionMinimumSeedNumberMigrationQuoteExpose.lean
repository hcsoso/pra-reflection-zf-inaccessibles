import TimeTravelZF.CertificateSessionMinimumSeedNumberMigrationQuoteTransport
import TimeTravelZF.CertificateSessionMinimumBodyInduction
import TimeTravelZF.CertificateSessionMinimumSeedDenotationSum
set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Uniform.Fields.SeedScanner.Quote
open Program Stopping PRLogic PRA Scan Assembly Parameter
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open Inaccessible.Induction Inaccessible.Induction.Provenance
open ClaimCode.Path.ArithmeticRead (direct directValid)
open Template (Row pairMove)
open SourceProgram.Checked.AllowanceRead (target)
open AnswerCode.Route.Service (numeralStep)
set_option maxRecDepth 9000
set_option maxHeartbeats 300000
set_option pp.maxSteps 85
variable {n m r : Nat} {Δ : List (Formula n)} {w g x y z : Term n}
open TreeScan.Travel (pair fst snd)
open TreeScan.Travel.Agreement hiding project
open Scan.MP
open SeedDenotation (tagEq pairEq)
open Translation (split leftAt rightAt fromLeft fromRight fromTail)
open Matrix (shape)
open TreeScan.Travel.Agreement.ProofTree.Depth.Ledger
variable {p q a b : Term n}
open TreeScan.Travel.Inputs (Test.code Test.correct)
open BodyInduction (Closed holds)
open Script.Counter (specializeAt countNil countNode nilTuple snocTuple block)
open RootCut (four)
open TupleCode (blocks layer)
open SeedInput
variable {i : Term n}
open TreeScan
open Script.Scan (passLive needLive)
open Script.Counter (omegaCode wrapEq)
open Inaccessible

namespace Expose
def general (σ : Fin 6 → Term 2) (τ : Fin 4 → Term 2)
    (a : Proof hypotheses (.eq (Pattern.expr σ (.binary .conclusionAt (.var 1) (.var 2))) (τ 3)))
    (b : Proof hypotheses (.eq (Pattern.expr σ omegaCode) (τ 0)))
    (c : Proof hypotheses (.eq (σ 5) (τ 1))) :
    Proof hypotheses (.eq (Pattern.form (direct σ) (resultAt (.var 1) (.var 2) (.var 5)))
      (Unary.compareAt τ)) := by
  have r := blockMove (σ := σ) (τ := τ) (a := omegaCode) (b := .var 5)
    (c := .var 0) (d := .var 1) b c
  have u := renderMove (σ := σ) (τ := τ)
    (a := .binary .conclusionAt (.var 1) (.var 2)) (b := .var 3) a
  have v := renderMove (σ := σ) (τ := τ)
    (a := block omegaCode (.var 5)) (b := block (.var 0) (.var 1)) r
  exact pairMove 1 u v

def specific {i e a o b t : Term 2} (d : Term 2)
    (h : Proof hypotheses (.eq (Translation.bin (program .conclusionAt) (target e) (Fold.bag i)) t))
    (p : Proof hypotheses (.eq (Pattern.expr (vec i e a) omegaCode) o))
    (q : Proof hypotheses (.eq (Fold.run i a) b)) :
    Proof hypotheses (.eq (Pattern.form (direct (vec i e a)) (resultAt (.var 1) (.var 2) (.var 5)))
      (Unary.compareAt (four o b d t))) :=
  general _ _ h p q

def transport (k : Nat) :
    Proof hypotheses (.eq (Pattern.form (direct assignment) (resultAt (.var 1) (.var 2) (.var 5)))
      (Unary.compareAt (Unary.dataAt k))) :=
  specific (i := .var 0) (e := .var 1) (a := matrix) (o := TupleCode.omega) (b := TupleCode.args)
    (t := RootCut.target) (TupleCode.entry k) targetEq.symmEq (omega assignment) tail

def exposed {g : Term 2} (k : Nat) (ctx : Proof hypotheses (envOk width g)) :
    Row hypotheses width g (Unary.compareAt (Unary.dataAt k)) := by
  have ok : Proof hypotheses (Uniform.admissible (.var 0) (.var 1)) := .logical (.premise .zero)
  have h := BodyInduction.body Shape.closed (pair width g) ok
  exact (conclusion ctx ok (withinSelf width) (Shape.quoted ctx h)).cast (transport k)

end Expose

end TimeTravelZF.Arithmetic.Certificate.Uniform.Fields.SeedScanner.Quote
namespace TimeTravelZF.Arithmetic.Certificate.Uniform.Fields.SeedScanner
open PRLogic PRA Assembly
def expose (k : Nat) {G : Term 2} (ctx : Proof hypotheses (envOk width G)) :
    Template.Row hypotheses width G (Unary.compareAt (Unary.dataAt k)) :=
  Quote.Expose.exposed k ctx
end TimeTravelZF.Arithmetic.Certificate.Uniform.Fields.SeedScanner
namespace TimeTravelZF.Arithmetic.Certificate.Uniform.Fields.SeedScanner.Quote
end TimeTravelZF.Arithmetic.Certificate.Uniform.Fields.SeedScanner.Quote