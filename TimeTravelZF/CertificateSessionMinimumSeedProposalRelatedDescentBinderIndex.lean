import TimeTravelZF.CertificateSessionMinimumSeedProposalRelatedDescentPlain
import TimeTravelZF.CertificateSessionMinimumSeedProposalBookWitness
import TimeTravelZF.CertificateSessionMinimumSeedProposalRelatedInstantiationCancel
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

def mark (g a : Term n) := present (C g) (R a)
def markOf (ca : Proof Δ (canonical g)) (fa : Proof Δ (fixed a)) (m : Proof Δ (present g a)) :
    Proof Δ (mark g a) := memTransport ca fa m
def here (a g : Term n) : Proof Δ (mark (cons a g) a) :=
  memTransport (Opening.push a g) (.refl _) (presentHead _ _)
def later (b : Term n) (h : Proof Δ (mark g a)) : Proof Δ (mark (cons b g) a) :=
  memTransport (Opening.push _ _) (.refl _) (presentTail _ h)
def posJoin (h : Proof Δ (mark g (targetJoin a b))) : Proof Δ (present (C g) (targetJoin (R a) (R b))) :=
  memTransport (.refl _) (Opening.both _ _).symmEq h
def negJoin (h : Proof Δ (mark g (deny (targetJoin a b)))) :
    Proof Δ (present (C g) (deny (targetJoin (R a) (R b)))) :=
  memTransport (.refl _) ((denyEq _).eqTrans (tagMap 8 (Opening.both _ _))).symmEq h
def twice (h : Proof Δ (mark g (deny (deny a)))) : Proof Δ (present (C g) (deny (deny (R a)))) :=
  memTransport (.refl _) ((denyEq _).eqTrans (tagMap 8 (denyEq _))).symmEq h

def close (z : Term n) (h : Proof Δ (mark g a)) (e : Proof Δ (mark g (deny a))) :
    Proof Δ (proofAt P z g (clashTree a g)) :=
  clash S h (memTransport (.refl _) (denyEq _).symmEq e)

def reject (a g : Term n) := clashTree a (cons (deny a) g)
def rejectAt (z : Term n) (h : Proof Δ (mark g a)) :
    Proof Δ (proofAt P z (cons (deny a) g) (reject a g)) :=
  close S z (later _ h) (here _ _)

def implies (a b g : Term n) :=
  Descend.fork a (deny b) g (reject a g) (reject (deny b) g)
def impliesAt (z : Term n) (h : Proof Δ (mark g (impAt a b))) (u : Proof Δ (mark g a))
    (v : Proof Δ (mark g (deny b))) :
    Proof Δ (proofAt P z g (implies a b g)) :=
  fork S (negJoin h) (rejectAt S z u) (rejectAt S z v)

def useIff (w g : Term n) :=
  let a := impAt (covered w) Shape.index
  let b := impAt Shape.index (covered w)
  AddressCode.unpack a b g (implies (covered w) Shape.index (cons a (cons b g)))

def useIffAt (z : Term n) (h : Proof Δ (mark g (equivalent w))) (u : Proof Δ (mark g (covered w)))
    (v : Proof Δ (mark g (deny Shape.index))) :
    Proof Δ (proofAt P z g (useIff w g)) :=
  unpack S (posJoin h) (impliesAt S z (here _ _) (later _ (later _ u)) (later _ (later _ v)))

def negative (w g : Term n) :=
  let a := Term.unary AuxCode.least w
  let y := deny (equivalent w)
  Descend.fork a y g (reject a g) (doubleTree (equivalent w) (cons (deny y) g)
    (useIff w (cons (equivalent w) (cons (deny y) g))))

def negativeAt (z : Term n) (h : Proof Δ (mark g (deny (omegaAt w))))
    (least : Proof Δ (mark g (.unary AuxCode.least w))) (u : Proof Δ (mark g (covered w)))
    (v : Proof Δ (mark g (deny Shape.index))) : Proof Δ (proofAt P z g (negative w g)) :=
  fork S (negJoin h) (rejectAt S z least) (double S (twice (here _ _))
    (useIffAt S z (here _ _) (later _ (later _ u)) (later _ (later _ v))))

def noIndex (w g : Term n) :=
  cutTree (omegaAt w) g (Shape.omegaTree w g) (negative w (cons (deny (omegaAt w)) g))

include S T B in
def noIndexAt (z : Term n) (cg : Proof Δ (canonical g)) (least : Proof Δ (mark g (.unary AuxCode.least w)))
    (u : Proof Δ (mark g (covered w))) (v : Proof Δ (mark g (deny Shape.index))) :
    Proof Δ (proofAt P z g (noIndex w g)) :=
  cut S (Shape.omegaProof S T B w z cg)
    (negativeAt S z (here _ _) (later _ least) (later _ u) (later _ v))
end Bind
end Descent
end TimeTravelZF.Arithmetic.Certificate.Parameter.ScanTable.LaunchCode.ForEngine.Outer