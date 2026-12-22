import TimeTravelZF.CertificateSessionMinimumSeedProposalRelatedDescentCells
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

def child {i : Term n} (h : Proof Δ (valid P z (Descend.frame x i k g) v)) :
    Proof Δ (proofAt P z g v) :=
  proofMap (restEq (restEq (restEq (.refl (cons x (cons i (cons k g))))))).symmEq (.refl _) h

variable (S : Opening.Supports .number P NumberLift.check)

def linkNeg (h : Proof Δ (data s)) (t : Proof Δ (tag s 1)) (u : Proof Δ (valid P z (nextNeg s) v)) :
    Proof Δ (valid P z s (Descend.combineNeg s v)) := by
  have a := viewFixed (Descend.reverseFlag s) (negativeOk h t)
  have e := (mapTwo .nodeCode (.refl (.numeral 8)) a).eqTrans (viewNeg (Descend.reverseFlag s) h t).symmEq
  exact double S (memTransport h.conjRight.conjLeft.conjLeft (mapTwo .nodeCode (.refl _) e)
    h.conjRight.conjRight.conjRight) (child u)

def joined (i : Term n) (h : Proof Δ (data s)) (t : Proof Δ (tag s 2)) :
    Proof Δ (.eq (targetJoin (R (Descend.view i (widthAt s) (Descend.lhs s)))
      (R (Descend.view i (widthAt s) (Descend.rhs s)))) (Descend.view i (widthAt s) (TupleCode.first s))) :=
  (mapTwo .nodeCode (.refl _) (mapTwo .pairCode (viewFixed i (pairOk h t).conjLeft)
    (viewFixed i (pairOk h t).conjRight))).eqTrans (viewJoin i h t).symmEq

def linkPair (h : Proof Δ (data s)) (t : Proof Δ (tag s 2))
    (u : Proof Δ (valid P z (nextConj s (Descend.lhs s)) v))
    (q : Proof Δ (valid P z (nextConj s (Descend.rhs s)) w)) :
    Proof Δ (valid P z s (Descend.combineConj s v w)) :=
  unpack S (memTransport h.conjRight.conjLeft.conjLeft (joined (flag s) h t) h.conjRight.conjRight.conjLeft)
    (fork S (memTransport (expanded h t).conjLeft (mapTwo .nodeCode (.refl _) (joined (Descend.reverseFlag s) h t))
      (presentTail _ (presentTail _ h.conjRight.conjRight.conjRight))) (child u) (child q))

def connect (S : Opening.Supports .number P NumberLift.check) : Connect P where
  neg := linkNeg S
  conj := linkPair S
end Descent
end TimeTravelZF.Arithmetic.Certificate.Parameter.ScanTable.LaunchCode.ForEngine.Outer