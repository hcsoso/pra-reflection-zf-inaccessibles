import TimeTravelZF.CertificateSessionMinimumSeedProposalRelatedDescentBinderShrink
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

def coveredFixed (w : Term n) : Proof Δ (fixed (covered w)) :=
  NumberLift.rewrite (Shape.belongs 0 1 (Shape.atW w) Shape.literal 0)
    (Shape.fixedLit _ _ _)

def pending (w b g : Term n) :=
  cons (covered w) (cons b (cons (targetJoin (covered w) b) (liftO g)))
def labeled (w b g : Term n) :=
  cons (Part.rep .zero) (liftN (cons Shape.index (pending w b g)))

def readBody (w b c g l : Term n) :=
  let a := covered w
  let h := targetJoin a b
  let y := labeled w b g
  AddressCode.witness h g
    (AddressCode.unpack a b (cons h (liftO g))
      (takeIndex w (pending w b g)
        (numInstance c y (keepTree (rawCtx b (deny c) g) (cons (deny c) y) l))))

include S T B N in
def readAt (cg : Proof Δ (canonical g)) (fb : Proof Δ (fixed b)) (fc : Proof Δ (fixed c))
    (ob : Proof Δ (Inert.fixed b)) (nc : Proof Δ (Plain.fixed c))
    (least : Proof Δ (present (liftO g) (.unary AuxCode.least w)))
    (pos : Proof Δ (present g (tagTerm 10 (targetJoin (covered w) b))))
    (neg : Proof Δ (present g (deny (tagTerm 11 c))))
    (u : Proof Δ (proofAt P z (rawCtx b (deny c) g) l)) :
    Proof Δ (proofAt P z g (readBody w b c g l)) := by
  let a := covered w
  let h := targetJoin a b
  let j := pending w b g
  let y := labeled w b g
  have fa := coveredFixed (Δ := Δ) w
  have fh := NumberLift.both fa fb
  have base := pairCtx fh (objCtx cg)
  have cj : Proof Δ (canonical j) := pairCtx fa (pairCtx fb base)
  have lit := NumberLift.rep (Δ := Δ) .zero
  have cy : Proof Δ (canonical y) := pairCtx lit (numCtx (pairCtx (NumberLift.bind lit) cj))
  have v := markOf (objCtx cg) (NumberLift.least w) least
  refine witness S cg fh pos (unpack S (posJoin (here _ _))
    (takeIndexAt S T B N cj (later _ (later _ (later _ v))) (here _ _) ?_))
  have r : Proof Δ (present y (deny (tagTerm 11 (NumberFormula.D c .one)))) := by
    have old := memTransport (.refl _) ((Swap.objStart (deny (tagTerm 11 c))).eqTrans
      ((Elevate.run8 _ _).eqTrans (tagMap 8 ((Elevate.run11 _ _).eqTrans (tagMap 11 nc))))).symmEq (Inert.memO neg)
    have extra : Proof Δ (present (cons Shape.index j) (deny (tagTerm 11 c))) :=
      presentTail _ (presentTail _ (presentTail _ (presentTail _ old)))
    have e := (Inert.start (Δ := Δ) (deny (tagTerm 11 c))).eqTrans
      ((NumberLift.lift8 _ _).eqTrans (tagMap 8 (NumberLift.lift11 _ _)))
    exact presentTail _ (memTransport (.refl _) e.symmEq (Inert.memN extra))
  have m : Proof Δ (present (cons Shape.index j) b) := presentTail _ (presentTail _ (presentHead _ _))
  have sub : Proof Δ (Travel.sub (Inert.stage g) (liftN (cons Shape.index j))) :=
    numberTail _ (numberTail _ (numberTail _ (numberTail _ (included _))))
  exact numInstanceAt T cy fc r (shrink S cg (pairCtx (NumberLift.neg fc) cy) fb (NumberLift.neg fc)
    (presentTail _ (presentHead _ _)) (presentTail _ (presentTail _ (Inert.memSame m ob))) (presentHead _ _)
    (Travel.weaken _ (Travel.weaken _ sub)) u)
end Bind
end Descent
end TimeTravelZF.Arithmetic.Certificate.Parameter.ScanTable.LaunchCode.ForEngine.Outer