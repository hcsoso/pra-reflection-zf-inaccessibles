import TimeTravelZF.CertificateSessionMinimumSeedProposalRelatedDescentBinderGive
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

namespace Bind
open Inaccessible.Induction Aux Aux.Replay
open TreeScan.Travel.Agreement.ProofTree.Path.Retain.Related.Instantiation (concrete)
open Shape (covered equivalent omegaAt insideAt impAt variableZero index existsAt ind)
open Elevate (tagMap joinMap)
open AddressCode (liftO liftN)
open NumberLift (fixed)
variable (S : Opening.Supports .number P NumberLift.check) (T : Opening.Specialize.Support P concrete)
    (B : Books P) (N : NumberRule P)

open TreeScan.Travel.Agreement.ProofTree.Path.Retain.Related
open Descent.Inert (rawCtx)
open Archive.Links (memberBridge)
open Swap (objCons numberCons)
variable {f c : Term n}

def wAt (s : Term n) := Term.unary .succ (widthAt s)
def mat (s : Term n) := Term.binary AuxCode.matrix (wAt s) (arg s)
def sig (s : Term n) := Term.binary AuxCode.signed (arg s) .zero

def coveredInert (w : Term n) : Proof Δ (Inert.fixed (covered w)) := by
  have e := (Shape.belongs (Δ := Δ) 0 1 (Shape.atW w) Shape.literal 0)
  unfold belongsAt at e
  rw [Shape.embedEq] at e
  refine Inert.rewrite e ?_
  exact Inert.rewrite (Rename.embedTemplate _ _).symmEq
    (Inert.take (Quote.Embed.fixed Inert.closed .zero _ _))

def run (s l : Term n) :=
  Traversal.choose (flag s) (readBody (wAt s) (mat s) (sig s) (localCtx s) l)
    (giveBody (wAt s) (mat s) (sig s) (localCtx s) l)

def translated (h : Proof Δ (data s)) (t : Proof Δ (tag s 3)) :
    Proof Δ (.eq (.binary AuxCode.matrix (widthAt s) (TupleCode.first s))
      (tagTerm 10 (targetJoin (covered (wAt s)) (mat s)))) :=
  (mapTwo AuxCode.matrix (.refl _) (shapeAt h t)).eqTrans (matrixEx (binderOk h t))

def signed (h : Proof Δ (data s)) (t : Proof Δ (tag s 3)) :
    Proof Δ (.eq (.binary AuxCode.signed (TupleCode.first s) .zero) (tagTerm 11 (sig s))) :=
  (mapTwo AuxCode.signed (shapeAt h t) (.refl _)).eqTrans (Arity.binder _)

def fromChild (u : Proof Δ (valid P z (nextEx s) l))
    (p : Proof Δ (.eq b (Descend.view (flag s) (wAt s) (arg s))))
    (q : Proof Δ (.eq c (Descend.view (Descend.reverseFlag s) (wAt s) (arg s)))) :
    Proof Δ (proofAt P z (rawCtx b (deny c) (localCtx s)) l) :=
  proofMap (mapTwo .nodeCode Shape.literalRep (mapTwo .nodeCode p (mapTwo .nodeCode (tagMap 8 q) (.refl _))))
    (.refl _) (child u)

include S T B N in
def readStep (h : Proof Δ (data s)) (t : Proof Δ (tag s 3)) (u : Proof Δ (valid P z (nextEx s) l))
    (f : Proof Δ (.eq (flag s) .zero)) : Proof Δ (valid P z s (run s l)) := by
  have e := liveEq (Driver.chooseZero f .one .zero).symmEq (.succNotZero _)
  have ok := binderOk h t
  have p := h.conjRight.conjLeft
  have yes := (atZero f _ _).eqTrans (translated h t)
  have no := (atLive e (widthAt s) _).eqTrans (signed h t)
  exact proofMap (.refl _) (Driver.chooseZero f _ _) (readAt S T B N p.conjLeft (NumberLift.matrix ok)
    (NumberLift.Signed.signed ok) (Inert.matrix ok) (Plain.signed ok)
    (memTransport (.refl _) (Inert.leastStep _).symmEq (Inert.memO p.conjRight.conjLeft))
    (memTransport (.refl _) yes.symmEq h.conjRight.conjRight.conjLeft)
    (memTransport (.refl _) (tagMap 8 no.symmEq) h.conjRight.conjRight.conjRight)
    (fromChild u (atZero f _ _).symmEq (atLive e _ _).symmEq))

include S T B N in
def giveStep (h : Proof Δ (data s)) (t : Proof Δ (tag s 3)) (u : Proof Δ (valid P z (nextEx s) l))
    (f : Proof Δ (nonzeroTerm (flag s))) : Proof Δ (valid P z s (run s l)) := by
  have e := Driver.chooseLive f .one .zero
  have ok := binderOk h t
  have p := h.conjRight.conjLeft
  have yes := (atLive f (widthAt s) _).eqTrans (signed h t)
  have no := (atZero e _ _).eqTrans (translated h t)
  exact proofMap (.refl _) (Driver.chooseLive f _ _) (giveAt S T B N p.conjLeft (NumberLift.matrix ok)
    (NumberLift.Signed.signed ok) (Inert.conj (coveredInert _) (Inert.matrix ok)) (Plain.signed ok)
    (Inert.leastMem p.conjRight.conjLeft)
    (memTransport (.refl _) yes.symmEq h.conjRight.conjRight.conjLeft)
    (memTransport (.refl _) (tagMap 8 no.symmEq) h.conjRight.conjRight.conjRight)
    (fromChild u (atLive f _ _).symmEq (atZero e _ _).symmEq))

include S T B N in
def step (h : Proof Δ (data s)) (t : Proof Δ (tag s 3)) (u : Proof Δ (valid P z (nextEx s) l)) :
    Proof Δ (valid P z s (run s l)) :=
  Orient.split (.eq (flag s) .zero)
    (readStep S T B N (PRA.under _ h) (PRA.under _ t) (PRA.under _ u) assumeEq)
    (giveStep S T B N (PRA.under _ h) (PRA.under _ t) (PRA.under _ u) (.logical (.premise .zero)))
end Bind
end Descent
end TimeTravelZF.Arithmetic.Certificate.Parameter.ScanTable.LaunchCode.ForEngine.Outer