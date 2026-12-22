import TimeTravelZF.CertificateSessionMinimumSeedProposalOuterStructuralRule
import TimeTravelZF.CertificateSessionMinimumSeedProposalMainBatch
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

namespace Structural
open FixedLookup
open FixedLookup.NumberGate.LiteralPass (remainingThree)
open Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded
open Dynamic.Session
open Dynamic.Session.Prune (branch)
open FixedBook (full)
open Slot (registerNode registerContext)
open Inaccessible.Induction.Transfer.Index (legacy)
open Script.Scan (nonzeroTerm)
open TreeScan (ctx argument)
variable {x y z l r a b u g : Term n} {S : Slot 2}
attribute [local irreducible] Arithmetic.Certificate.program
attribute [local irreducible] TreeScan.scan
set_option maxHeartbeats 250000

open Template (pairMove)
open AnswerCode.Route.Service (numeralStep)
variable {W G U V X B : Term 2}
def numeral (τ : Fin m → Term n) (b : Bool) :
    Proof Δ (.eq (target (Kind.flag b)) (Pattern.expr τ (Kind.flag b))) := by
  cases b with
  | false => exact Quote.quoteZero
  | true =>
    exact (numeralStep .zero).eqTrans (mapTwo .nodeCode (.refl _)
      (mapTwo .nodeCode (.refl _) (mapTwo .nodeCode (.refl _)
        (mapTwo .nodeCode Quote.quoteZero (.refl _)))))

def evaluate (k : Kind) (τ : Fin m → Term n) (i : Fin m)
    (env : Proof Δ (envOk a g)) (e : τ i = target x)
    (h : Proof Δ (k.accepts x)) :
    Row Δ a g (Pattern.form (direct τ) (k.accepts (.var i))) := by
  let xs := Safe.args3 x (Kind.flag k.needL) (Kind.flag k.needR)
  let r := Quote.compile k.rule env xs
  have s := (mapOne Target.numerals h).eqTrans (numeral τ true)
  refine r.row.cast (pairMove 1 ?_ s)
  exact mapTwo .nodeCode (.refl _) (mapTwo .nodeCode (.refl _) (mapTwo .nodeCode (.refl _)
    (mapTwo .nodeCode (show Proof Δ (.eq (target x) (τ i)) from by rw [e]; exact .refl _)
      (mapTwo .nodeCode (numeral τ k.needL) (mapTwo .nodeCode (numeral τ k.needR) (.refl _))))))

def vector (u x : Term 2) :=
  Evaluation.args u (target x) (target (TreeScan.lhs x)) (target (TreeScan.rhs x))
def valid (x : Term 2) (v : Proof Γ (expression W U)) :
    ∀ i, Proof Γ (expression W (vector U x i)) :=
  Fin.cases v (Fin.cases (numeralOk _ _)
    (Fin.cases (numeralOk _ _) (Fin.cases (numeralOk _ _) (fun j => Fin.elim0 j))))

def leftAt (gt : 3 < S.arity) (env : Proof Γ (envOk W G)) (U X : Term 2) :
    Row Γ W G (S.form (direct (vector U X)) (.eq (TreeScan.lhs (.var 1)) (.var 2))) := by
  have l := Main.up env .leftCode (Main.up env .rightCode (Main.up env .pred
    (Quote.same env (numeralOk _ X))))
  exact l.row.cast (S.staticForm (direct (vector U X)) (.eq (TreeScan.lhs (.var 1)) (.var 2))
    (Nat.lt_of_lt_of_le (by decide) gt))
def rightAt (gt : 3 < S.arity) (env : Proof Γ (envOk W G)) (U X : Term 2) :
    Row Γ W G (S.form (direct (vector U X)) (.eq (TreeScan.rhs (.var 1)) (.var 3))) := by
  have l := Main.up env .rightCode (Main.up env .rightCode (Main.up env .pred
    (Quote.same env (numeralOk _ X))))
  exact l.row.cast (S.staticForm (direct (vector U X)) (.eq (TreeScan.rhs (.var 1)) (.var 3))
    (Nat.lt_of_lt_of_le (by decide) gt))
end Structural
end TimeTravelZF.Arithmetic.Certificate.Parameter.ScanTable.LaunchCode.ForEngine.Outer