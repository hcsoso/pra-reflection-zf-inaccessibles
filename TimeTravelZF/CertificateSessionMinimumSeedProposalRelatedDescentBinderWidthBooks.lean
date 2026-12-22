import TimeTravelZF.CertificateSessionMinimumSeedProposalRelatedDescentBinderWidthScope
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

open Inaccessible.Induction Aux Aux.Replay
namespace Width
open ObjectWalk.DiagonalRead (accepts widthTest)
open Opening.Specialize (openAt)
variable {c f : Term n}

namespace BinderProof
open Shape (covered equivalent omegaAt insideAt impAt variableZero existsAt ind)
open NumberLift (fixed)

structure Books where
  omega {n : Nat} {Δ : List (Formula n)} {d w : Term n} (g : Term n)
    (e : Proof Δ (Internal.lower d (.unary .succ w))) : Proof Δ (wide d (Shape.omegaTree w g))
  inside {n : Nat} {Δ : List (Formula n)} {d w : Term n} (g : Term n)
    (e : Proof Δ (Internal.lower d (.unary .succ w))) : Proof Δ (wide d (Shape.insideTree w g))
  existence {n : Nat} {Δ : List (Formula n)} (d g : Term n) :
    Proof Δ (wide d (Shape.existenceTree g))

variable (W : Books)

def reject (a g d : Term n) : Proof Δ (wide d (Bind.reject a g)) := clash _ _ _
def implies (g : Term n) (p : Scoped Δ d a) (q : Scoped Δ d b) :
    Proof Δ (wide d (Bind.implies a b g)) :=
  fork _ _ _ p.fit q.neg.fit (reject _ _ _) (reject _ _ _)
def useIff (g : Term n) (e : Proof Δ (Internal.lower d (.unary .succ w))) :
    Proof Δ (wide d (Bind.useIff w g)) :=
  Opening.Width.unpack _ _ _ (implies _ (memberAt e) (represented (zeroLe e)).exN)

def negative (g : Term n) (e : Proof Δ (Internal.lower d (.unary .succ w))) :
    Proof Δ (wide d (Bind.negative w g)) :=
  fork _ _ _ (least e).fit (iffAt e).neg.fit (reject _ _ _)
    (double _ _ (iffAt e).fit (useIff _ e))

def failInside (g : Term n) (e : Proof Δ (Internal.lower d (.unary .succ w))) :
    Proof Δ (wide d (Bind.failInside w g)) := by
  have a := inductiveAt e
  have b := represented (zeroLe e)
  exact fork _ _ _ (a.both b).fit (memberAt e).neg.fit
    (fork _ _ _ a.fit b.fit (reject _ _ _) (reject _ _ _)) (reject _ _ _)

include W in
def noIndex (g : Term n) (e : Proof Δ (Internal.lower d (.unary .succ w))) :
    Proof Δ (wide d (Bind.noIndex w g)) :=
  cut (omegaFit e).fit (W.omega _ e) (negative _ e) g
include W in
def noMember (g : Term n) (e : Proof Δ (Internal.lower d (.unary .succ w))) :
    Proof Δ (wide d (Bind.noMember w g)) :=
  cut (insideFit e).fit (W.inside _ e) (Opening.Width.unpack _ _ _ (failInside _ e)) g
include W in
def takeIndex (g : Term n) (e : Proof Δ (Internal.lower d (.unary .succ w))) (h : Proof Δ (wide d l)) :
    Proof Δ (wide d (Bind.takeIndex w g l)) :=
  cut (represented (zeroLe e)).exN.fit (witnessN _ _ h) (noIndex W _ e) g
include W in
def choose (g : Term n) (h : Proof Δ (wide (.unary .succ d) l)) :
    Proof Δ (wide d (Bind.choose g l)) :=
  cut (existence d).fit (witness _ _ h) (W.existence _ _) g
end BinderProof
end Width
end Descent
end TimeTravelZF.Arithmetic.Certificate.Parameter.ScanTable.LaunchCode.ForEngine.Outer