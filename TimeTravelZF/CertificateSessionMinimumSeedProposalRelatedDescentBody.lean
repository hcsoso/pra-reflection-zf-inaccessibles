import TimeTravelZF.CertificateSessionMinimumSeedProposalRelatedDescentNext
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



open Descend (widthAt flag localCtx pos opp deny)
open TreeScan (present)
variable {P : Program 2} {atom binder : Term 3}

open Script.Scan (needLive passLive)
open ArityProgram (formulaArity)
open Descend (arg nextNeg nextConj nextEx)
open Sequence (headEq restEq)

def protocol (N : Next) (C : Connect P) (A : Atomic P atom) (B : Binder P binder) :
    (driver P atom binder).Protocol where
  positive := Driver.positive _
  leaf := by
    intro n Δ z s h e
    have t := sole (recover h) e
    exact Driver.validMap (.refl _) (merge P atom binder t .zero .zero)
      (give atom binder (A z (recover h) t))
  enter := enter N
  unary := by
    intro n Δ z s v h e g y
    refine branch (recover h) ?_
    intro j bound t
    have q := deg P atom binder t
    have l := leftChild P atom binder t
    have m := merge P atom binder t v .zero
    have ok := PRA.under (tag s j) (recover h)
    have a := take (Driver.validMap l.symmEq (.refl _) (PRA.under _ y))
    match j with
    | 0 => exact .absurd ((PRA.under _ e).impElim q)
    | 1 => exact Driver.validMap (.refl _) m (give atom binder (C.neg ok t a))
    | 2 =>
      have f := ((mapOne .pred q).eqTrans (predSucc _)).symmEq.eqTrans (PRA.under _ g)
      exact .absurd (.impElim (.succNotZero _) f)
    | 3 => exact Driver.validMap (.refl _) m (give atom binder (B z ok t a))
    | _+4 => omega
  other := by
    intro n Δ z s h e g
    have t := forked (recover h) e g
    exact Driver.activeMap (rightChild P atom binder s)
      (allow _ _ _ _ (N.conj (recover h) t).conjRight)
  binary := by
    intro n Δ z s v w h e g x y
    have t := forked (recover h) e g
    have a := take (Driver.validMap (leftChild P atom binder t).symmEq (.refl _) x)
    have b := take (Driver.validMap (rightChild P atom binder s).symmEq (.refl _) y)
    exact Driver.validMap (.refl _) (merge P atom binder t v w)
      (give atom binder (C.conj (recover h) t a b))

def execute (N : Next) (C : Connect P) (A : Atomic P atom) (B : Binder P binder)
    (z : Term n) (h : Proof Δ (data s)) :
    Proof Δ (valid P z s (.binary (Descend.machine atom binder).parts.rules.execute (TupleCode.first s) s)) :=
  take (Driver.execute (protocol N C A B) (allow atom binder P z h))

def body (N : Next) (C : Connect P) (A : Atomic P atom) (B : Binder P binder)
    (z : Term 2) (h : Proof Γ (data Descend.seed)) :
    let u := Descend.transfer atom binder
    Proof Γ (.conj (TreeSyntax.ok u) (Opening.good P z OpenCode.context (Evaluation.lower u))) := by
  let s := Descend.seed
  have a := allow atom binder P z h
  have q := Driver.execute (protocol N C A B) a
  have e := headEq (Δ := Γ) (.refl (cons (.var (n := 2) 1)
    (cons .zero (cons (.var 0) OpenCode.context))))
  have r := take (Driver.validMap (.refl _) (mapTwo (driver P atom binder).f.execute e.symmEq (.refl s)) q)
  have g := restEq (restEq (restEq (Δ := Γ) (.refl (cons (.var (n := 2) 1)
    (cons .zero (cons (.var 0) OpenCode.context))))))
  exact .conjIntro r.conjLeft (Opening.trans g.symmEq (.refl _) r.conjRight)
end Descent
end TimeTravelZF.Arithmetic.Certificate.Parameter.ScanTable.LaunchCode.ForEngine.Outer