import TimeTravelZF.CertificateSessionMinimumSeedProposalRelatedDescentRunAll
import TimeTravelZF.CertificateSessionMinimumSeedProposalOuterOpenNumber
import TimeTravelZF.CertificateSessionMinimumSeedProposalStockAccess
import TimeTravelZF.CertificateSessionMinimumSeedScannerEither
import TimeTravelZF.CertificateSessionMinimumSeedSwitchLoop
import TimeTravelZF.CertificateSessionMinimumSeedScannerGenerator
set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Parameter.ScanTable.LaunchCode.ForEngine.Outer
open Program PRLogic PRA Scan Assembly
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open TreeScan
open TreeScan.Travel.Agreement hiding project
open Uniform.Fields.SeedScanner
open ClaimCode.Path.ArithmeticRead (direct directValid)
open ClaimCode.Path (fromEnv)
open Template (Row HistoryRow)
open Template.Standard (Admissible)
open Pattern (Slots)
open MinimumFold.Pack (Expressible)
open MinimumFold.Pack.ContextCode
open Uniform (hypotheses)
variable {n m d : Nat} {Δ : List (Formula n)} {Γ : List (Formula 2)}
variable {w g a b c x y z : Term 2} {L : HistoryInduction.Language}
set_option maxHeartbeats 450000
set_option maxRecDepth 7500
set_option pp.maxSteps 130
open TreeScan.Travel (size cat catNil)
open CompileTerm.Checked.Cursor (post state subState preNil atTail atHead splitPost atEnd)
variable {i t : Term n}
open TreeScan.Travel.Inputs.Test (termEq)
open Inaccessible.Deduction.Permanent.Merge.Reserve.History (numberSubst)
variable {e p q r u v : Term n}
open TreeScan.Travel (fst snd pair)
open MinimumFold.Pack (bind)
open PathFold.Packed
open Loop (X I)
open TreeScan.Travel.Inputs
open TreeScan.Travel (Law catCons)
open Scan.MP
open Stopping
open Uniform.Fields.SeedScanner.Quote (Link)
open SourceProgram.Checked.AllowanceRead (target)
open Safe (apply3)


namespace Descent
open TupleCode (first rest)
open Script.Scan (nonzeroTerm liveEq)
open Traversal (Rules choose)
attribute [local irreducible] Arithmetic.Certificate.program
variable {x y z a b d k s l h j w : Term n}


namespace Driver
variable {D : Driver}
open Sequence (headEq restEq)

def executeEq (f : Traversal.Rules) (d s : Term n) :
    Proof Δ (.eq (.binary f.execute d s) (TupleCode.first (rest
      (.binary (TupleCode.run f.step) (.unary Traversal.count d) (Traversal.push s .zero))))) := by
  have e := termEq (Δ := Δ) (slots d s) (TupleCode.first (rest (.binary (TupleCode.run f.step)
    (.unary Traversal.count (.var 0)) (Traversal.push (.var 1) .zero))))
  simp only [TupleCode.first,rest,Traversal.push,cons,Term.subst_binary,Term.subst_unary,
    Term.subst_zero,Term.subst] at e
  exact e

def resultAt (C : D.Protocol) (p : Term n) (h : Proof Δ (D.active (fst p) (snd p))) :
    Proof Δ (D.valid (fst p) (snd p) (.binary D.f.execute (.unary D.rank (snd p)) (snd p))) := by
  let b := D.pay (snd p)
  have r := (runAll C p b).impElim h
  have e := (mapTwo .sub (zeroAdd (Δ := Δ) b).symmEq (.refl b)).eqTrans (cancelAdd .zero b)
  exact validMap (.refl _) (executeEq D.f _ _) (complete C (transport r e (.refl _)))

/-- A proof of the local clauses suffices for the entire bounded depth-first traversal. -/
def execute (C : D.Protocol) (h : Proof Δ (D.active z s)) :
    Proof Δ (D.valid z s (.binary D.f.execute (.unary D.rank s) s)) := by
  have l := pairFields.left (Γ := Δ) z s
  have r := pairFields.right (Γ := Δ) z s
  have a := (mapTwo D.legal l r).eqTrans h
  have e := mapTwo D.f.execute (mapOne D.rank r) r
  exact (mapThree D.result l r e).symmEq.eqTrans (resultAt C (pair z s) a)
end Driver
end Descent
end TimeTravelZF.Arithmetic.Certificate.Parameter.ScanTable.LaunchCode.ForEngine.Outer