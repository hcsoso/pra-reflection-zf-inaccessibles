import TimeTravelZF.CertificateSessionMinimumSeedProposalStockLoop
import TimeTravelZF.CertificateSessionMinimumSeedProposalOuterLookupChildren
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


namespace Layout
variable {t : Term 2}
variable (B : Layout)
theorem visit (fit : B.Fits) (source : B.Source t) (P : Program 2) (z : Term 2)
    (closed : Proof B.ambient (Route.holds P z t))
    (paths : Proof B.ambient (.eq (B.pathsAt X) (Route.paths t)))
    (deny : ∀ y, Proof B.ambient (Lookup.occurs (Route.paths t) t y) →
      Proof B.ambient (.eq (.binary P z y) .one) →
      Nonempty (HistoryRow L B.ambient (B.loop.size X) (B.loop.env X) (B.missAt y))) :
    Nonempty (B.Distinct L) := by
  have v := fit (Γ := B.ambient) (.logical (.premise (.succ .zero)))
  have lt : Proof B.ambient (lower (size (B.pathsAt X)) (.unary .succ I)) := .logical (.premise .zero)
  have lt' := TreeScan.replaceBound (mapOne Lists.size paths) (.refl _) lt
  have r := Route.access P closed lt'
  have eq : Proof B.ambient (.eq (item I (B.pathsAt X)) (item I (Route.paths t))) :=
    mapOne .leftCode (mapOne .pred (mapTwo Base.drop (mapTwo .sub (mapOne Lists.size paths) (.refl _)) paths))

  have mem := Lookup.atItem lt'
  have diff : Proof B.ambient (Lookup.occurs (Route.paths t) t
      (Route.follow (item I (B.pathsAt X)) t)) := by
    refine .impIntro ((PRA.under _ mem).impElim ?_)
    exact Route.transport Lookup.different (.refl _)
      (mapTwo .pairCode (mapTwo Route.travel (PRA.under _ eq.symmEq) (.refl t)) (.refl t))
      (.logical (.premise .zero))
  obtain ⟨row⟩ := deny _ diff ((mapTwo P (.refl _) (mapTwo Route.travel eq (.refl _))).eqTrans r)
  exact ⟨Evaluation.deny ⟨v.ctx,v.node,v.left,v.right⟩ v.root _ source row⟩
end Layout
end TimeTravelZF.Arithmetic.Certificate.Parameter.ScanTable.LaunchCode.ForEngine.Outer
