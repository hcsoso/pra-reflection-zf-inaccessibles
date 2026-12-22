import TimeTravelZF.CertificateSessionMinimumSeedProposalRelatedDescentBinderWidthBooks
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

variable (W : Books)
open Descent.Bind (mat sig wAt)
include W in
def read (g : Term n) (e : Proof Δ (Internal.lower (.unary .succ d) (.unary .succ w)))
    (fc : Scoped Δ (.unary .succ d) c) (child : Proof Δ (wide (.unary .succ d) l)) (b : Term n) :
    Proof Δ (wide d (Bind.readBody w b c g l)) :=
  witness _ _ (Opening.Width.unpack _ _ _ (takeIndex W _ e
    (number _ _ _ _ _ fc.fit (keepCtx _ _ _) (keep _ _ child))))

include W in
def give (g : Term n) (e : Proof Δ (Internal.lower (.unary .succ d) (.unary .succ w)))
    (fb : Scoped Δ (.unary .succ d) b) (child : Proof Δ (wide (.unary .succ d) l)) (c : Term n) :
    Proof Δ (wide d (Bind.giveBody w b c g l)) :=
  witnessN _ _ (choose W _ (object _ .zero _ _ _ (zeroLe e) ((memberAt e).both fb).fit
    (forkCtx _ _ _ _ _) (fork _ _ _ (memberAt e).fit fb.fit (noMember W _ e) (keep _ _ child))))

def advance (k z : Term n) : Proof Δ (.eq (sizeAt (.unary .succ k) z) (.unary .succ (sizeAt k z))) :=
  (addComm _ _).eqTrans ((addSucc _ _).eqTrans (mapOne .succ (addComm _ _)))
def rawMat (e : Proof Δ (Internal.lower d (.unary .succ (wAt s))))
    (ok : Proof Δ (Uniform.admissible (wAt s) (arg s))) : Scoped Δ d (mat s) :=
  ⟨NumberLift.matrix ok, ObjectRoom.Checked.extend e (ObjectRoom.move
    (unaryComp (Source.render ZF.Bisimulation.templates) _ (slots (wAt s) (arg s))
      (.refl (Quote.Expose.body (wAt s) (arg s)))) (EmbeddedRoom.render (BodyInduction.Scope.body ok)))⟩
def rawSig (e : Proof Δ (Internal.lower d (.unary .succ (wAt s))))
    (ok : Proof Δ (Uniform.admissible (wAt s) (arg s))) : Scoped Δ d (sig s) :=
  ⟨NumberLift.Signed.signed ok,ObjectRoom.Checked.extend e
    (ObjectRoom.larger (ObjectRoom.Signed.read ok).conjLeft)⟩

include W in
def step (h : Proof Δ (data s)) (t : Proof Δ (tag s 3)) (u : Proof Δ (valid z (nextEx s) l)) :
    Proof Δ (valid z s (Bind.run s l)) := by
  have ok := binderOk h t
  have e := incBound (fitOfGap (Δ := Δ) (Proof.refl (sizeAt (widthAt s) z)))
  have v := WidthScan.change (.refl _) (advance (widthAt s) z) (Width.child u)
  have a := read W (localCtx s) e (rawSig (s := s) e ok) v (mat s)
  have b := give W (localCtx s) e (rawMat (s := s) e ok) v (sig s)
  refine Orient.split (.eq (flag s) .zero) ?_ ?_
  · exact WidthScan.change (mapOne lowerCode (ContextRead.move (Driver.chooseZero assumeEq _ _))).symmEq
      (.refl _) (PRA.under _ a)
  · exact WidthScan.change (mapOne lowerCode (ContextRead.move
      (Driver.chooseLive (.logical (.premise .zero)) _ _))).symmEq (.refl _) (PRA.under _ b)

include W in
def certified : Binder Bind.program := by
  intro n Δ s l z h t u
  unfold Bind.program
  rw [Bind.runSub]
  exact step W h t u
end BinderProof
end Width
end Descent
end TimeTravelZF.Arithmetic.Certificate.Parameter.ScanTable.LaunchCode.ForEngine.Outer