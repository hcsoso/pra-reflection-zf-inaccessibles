import TimeTravelZF.CertificateSessionMinimumSeedProposalOuterBundle
import TimeTravelZF.CertificateSessionMinimumSeedNumberMigrationQuoteCompile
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

namespace Evaluation
variable {t e : Term 2}
open Indexed (fetch W)

def deny (h : Ready Γ w g a b c) (sym : Proof Γ (symbolOk (.numeral 3) e))
    (p : Term 2) (v : Row Γ w g (eval e a b c t))
    (r : HistoryRow L Γ w g (Assembly.neg (equals a (SourceProgram.Checked.AllowanceRead.target (Route.follow p t))))) :
    HistoryRow L Γ w g (differs (.binary PathCode.travel p e) a b c) := by
  let y := apply3 (.binary PathCode.travel p e) a b c
  let z := target (Route.follow p t)
  let σ := Safe.args3 a y z
  have ok : ∀ i, Proof Γ (expression w (σ i)) := Fin.cases h.node
    (Fin.cases (applied h (SeedSymbols.travel p sym)) (Fin.cases (numeralOk _ _) (fun i => Fin.elim0 i)))
  have law : Proof (n := 3) [] (.imp (.eq (.var 1) (.var 2))
      (.imp (Formula.eq (.var 0) (.var 2)).neg (Formula.eq (.var 0) (.var 1)).neg)) :=
    .impIntro (.impIntro (.impIntro (.impElim (.logical (.premise (.succ .zero)))
      (Proof.eqTrans (.logical (.premise .zero)) (.logical (.premise (.succ (.succ .zero))))))))
  let k := Template.Standard.applyFixed (directValid ok) (fromEnv h.ctx) law
  exact ((k.history L).apply ((run h p sym v).history L)).apply r

end Evaluation

namespace Layout
variable {t : Term 2}
variable (B : Layout)
def ambient := [lower (size (B.pathsAt X)) (.unary .succ I), B.loop.needs X]
def Source (t : Term 2) :=
  Row B.ambient (B.loop.size X) (B.loop.env X) (Evaluation.eval (B.rootAt X)
    (atInput X B.node) (atInput X B.left) (atInput X B.right) t)
def missAt (t : Term 2) := Assembly.neg (equals (atInput X B.node) (SourceProgram.Checked.AllowanceRead.target t))
def covered (fit : B.Fits) (source : B.Source t) (P : Program 2) (z : Term 2)
    (closed : Proof B.ambient (Route.holds P z t))
    (paths : Proof B.ambient (.eq (B.pathsAt X) (Route.paths t)))
    (deny : ∀ y, Proof B.ambient (.eq (.binary P z y) .one) →
      HistoryRow L B.ambient (B.loop.size X) (B.loop.env X) (B.missAt y)) :
    B.Distinct L := by
  have v := fit (Γ := B.ambient) (.logical (.premise (.succ .zero)))
  have lt : Proof B.ambient (lower (size (B.pathsAt X)) (.unary .succ I)) := .logical (.premise .zero)
  have lt' := TreeScan.replaceBound (mapOne Lists.size paths) (.refl _) lt
  have r := Route.access P closed lt'
  have eq : Proof B.ambient (.eq (item I (B.pathsAt X)) (item I (Route.paths t))) :=
    mapOne .leftCode (mapOne .pred (mapTwo Base.drop (mapTwo .sub (mapOne Lists.size paths) (.refl _)) paths))
  refine Evaluation.deny ⟨v.ctx,v.node,v.left,v.right⟩ v.root _ source (deny _ ?_)
  exact (mapTwo P (.refl _) (mapTwo Route.travel eq (.refl _))).eqTrans r
end Layout
end TimeTravelZF.Arithmetic.Certificate.Parameter.ScanTable.LaunchCode.ForEngine.Outer