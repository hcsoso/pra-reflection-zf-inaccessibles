import TimeTravelZF.CertificateSessionMinimumSeedProposalRelatedDescentView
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

open OpenCode (Part)
open TreeScan (memTransport presentHead presentTail)
open NumberLift (canonical pairCtx renameCtx)
variable {g : Term n}

open Lowering
open Opening (C R good)
open TreeScan (clashCell cutCell unaryCell terminal deniedCtx)
open TreeSyntax (ok)
open Evaluation (raw)
variable {S : Opening.Supports .number P NumberLift.check}

def live (P : Program 2) (z g x : Term n) :=
  Formula.conj (nonzeroTerm x) (.conj (.eq (TreeScan.ctx x) g) (Route.holds P z x))
def proofAt (P : Program 2) (z g x : Term n) :=
  Formula.conj (TreeSyntax.ok x) (Opening.good P z g (Evaluation.lower x))

def liveCtx (e : Proof Δ (.eq g a)) (h : Proof Δ (live P z a l)) : Proof Δ (live P z g l) :=
  .conjIntro h.conjLeft (.conjIntro (h.conjRight.conjLeft.eqTrans e.symmEq) h.conjRight.conjRight)

def construct {j : Nat} {s a g l r : Term n}
    (h : Proof Δ (Route.holds P z (Route.cell j s a g l r))) :
    Proof Δ (live P z g (Route.cell j s a g l r)) :=
  .conjIntro (Structural.Build.positive _ _ _ _ _) (.conjIntro (cellContext _ _ _ _ _) h)

variable (S : Opening.Supports .number P NumberLift.check)

def cutLive (u : Proof Δ (live P z (cons a g) l)) (v : Proof Δ (live P z (deniedCtx a g) r)) :
    Proof Δ (live P z g (cutCell a g l r)) :=
  construct (Route.binary P (S.rule z (k := .cut) (Structural.Build.cut
    u.conjRight.conjLeft v.conjRight.conjLeft u.conjLeft v.conjLeft))
      u.conjRight.conjRight v.conjRight.conjRight)

def clashLive (u : Proof Δ (present g a)) (v : Proof Δ (present g (deny a))) :
    Proof Δ (live P z g (clashCell a g)) :=
  construct (Route.leaf P (by decide) (S.rule z (k := .clash) (Structural.Build.clash u v)))

def keepLive (sub : Proof Δ (Travel.sub a g)) (h : Proof Δ (live P z a l)) :
    Proof Δ (live P z g (unaryCell 1 a g l)) :=
  construct (Route.unary P (by decide) (S.rule z (k := .keep)
    (Structural.Build.keep sub h.conjRight.conjLeft h.conjLeft)) h.conjRight.conjRight)

def doubleLive (no : Proof Δ (present g (deny (deny a)))) (h : Proof Δ (live P z (cons a g) l)) :
    Proof Δ (live P z g (lowerDouble a g l)) :=
  cutLive S h (clashLive S (presentHead _ _) (presentTail _ no))

def splitLive (no : Proof Δ (present g (deny (targetJoin a b))))
    (l₁ : Proof Δ (live P z (deniedCtx a g) l)) (r₁ : Proof Δ (live P z (deniedCtx b g) r)) :
    Proof Δ (live P z g (lowerSplit a b g l r)) := by
  have h := Structural.Build.split (presentTail b (presentHead a g)) (presentHead b (cons a g))
    (presentTail b (presentTail a no))
  have e : Proof Δ (live P z (cons b (cons a g)) (terminal a b (cons b (cons a g)))) :=
    construct (Route.leaf P (by decide) (S.rule z (k := .split) h))
  have sub : Proof Δ (Travel.sub g g) := (Travel.diagonalLaw.prove Travel.diagonalRules g .zero .zero).conjLeft
  exact cutLive S (cutLive S e (keepLive S (Travel.subCons (Travel.memHead _ _)
    (Travel.weaken _ (Travel.weaken _ sub))) r₁)) l₁
end Descent
end TimeTravelZF.Arithmetic.Certificate.Parameter.ScanTable.LaunchCode.ForEngine.Outer