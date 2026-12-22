import TimeTravelZF.CertificateSessionMinimumSeedProposalRelatedDescentBinderWidthCells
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

structure Scoped (Δ : List (Formula n)) (d a : Term n) where
  normal : Proof Δ (fixed a)
  bound : Proof Δ (ObjectRoom.valid d a)

def Scoped.fit (h : Scoped Δ d a) : Proof Δ (fits d a) := formula h.normal h.bound

def Scoped.neg (h : Scoped Δ d a) : Scoped Δ d (deny a) :=
  ⟨NumberLift.neg h.normal, Bounds.transport (ObjectRoom.neg _).symmEq h.bound⟩

def Scoped.both (h : Scoped Δ d a) (k : Scoped Δ d b) : Scoped Δ d (targetJoin a b) :=
  ⟨NumberLift.both h.normal k.normal, ObjectRoom.joinValid h.bound k.bound⟩

def Scoped.imp (h : Scoped Δ d a) (k : Scoped Δ d b) : Scoped Δ d (impAt a b) :=
  (h.both k.neg).neg

def Scoped.ex (h : Scoped Δ (.unary .succ d) a) : Scoped Δ d (tagTerm 10 a) :=
  ⟨NumberLift.obj h.normal, ObjectRoom.bind h.bound⟩

def Scoped.exN (h : Scoped Δ d a) : Scoped Δ d (tagTerm 11 a) :=
  ⟨NumberLift.bind h.normal, Bounds.transport (ObjectRoom.num _).symmEq h.bound⟩

def Scoped.extend (h : Scoped Δ w a) (e : Proof Δ (Internal.lower d w)) : Scoped Δ d a :=
  ⟨h.normal,ObjectRoom.Checked.extend e h.bound⟩

def zeroLe (e : Proof Δ (Internal.lower d (.unary .succ w))) :
    Proof Δ (Internal.lower d .one) :=
  extendBound e (incBound (withinOf (zeroAdd _)))

def least (e : Proof Δ (Internal.lower d (.unary .succ w))) : Scoped Δ d (.unary AuxCode.least w) :=
  ⟨NumberLift.least w, ObjectRoom.Checked.extend e (ObjectRoom.move
    (unaryComp (Source.render ZF.Bisimulation.templates) EmbeddedCode.leastZF
      (Fin.cases w Fin.elim0) (.refl _)) (ObjectRoom.least w))⟩
def represented (e : Proof Δ (Internal.lower d .one)) : Scoped Δ d (Part.rep .zero) :=
  ⟨NumberLift.rep _,ObjectRoom.rep _ e⟩
def existence (d : Term n) : Scoped Δ d existsAt :=
  (represented (incBound (withinOf (zeroAdd d)))).ex
def memberAt (e : Proof Δ (Internal.lower d (.unary .succ w))) : Scoped Δ d (covered w) :=
  ⟨Bind.coveredFixed _,EmbeddedRoom.render (TreeScan.Clauses.atomScope 1 (by decide) (zeroLe e) e)⟩

def inductiveAt (e : Proof Δ (Internal.lower d (.unary .succ w))) : Scoped Δ d (ind w) := by
  have r : Proof Δ (ObjectRoom.valid d (targetJoin (ind w) (Bind.restLeast w))) :=
    ObjectRoom.move (Shape.least 1 (Shape.atW w) (Shape.realize Shape.trivialEnv) 0).symmEq (least e).bound
  exact ⟨Shape.fixed _ _ _ _ (Shape.regular Shape.reg), (Bounds.splitAt (ObjectRoom.join _ _) r).conjLeft⟩

def iffAt (e : Proof Δ (Internal.lower d (.unary .succ w))) : Scoped Δ d (equivalent w) := by
  have a := memberAt e
  have b := (represented (zeroLe e)).exN
  exact (a.imp b).both (b.imp a)

def omegaFit (e : Proof Δ (Internal.lower d (.unary .succ w))) : Scoped Δ d (omegaAt w) :=
  (least e).both (iffAt e).neg

def insideFit (e : Proof Δ (Internal.lower d (.unary .succ w))) : Scoped Δ d (insideAt w) :=
  ((inductiveAt e).both (represented (zeroLe e))).both (memberAt e).neg

end BinderProof
end Width
end Descent
end TimeTravelZF.Arithmetic.Certificate.Parameter.ScanTable.LaunchCode.ForEngine.Outer