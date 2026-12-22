import TimeTravelZF.CertificateSessionMinimumSeedProposalRelatedDescentBinderRead
import TimeTravelZF.CertificateSessionMinimumSeedProposalBookCancel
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

def objInstance (x g l : Term n) :=
  Opening.Specialize.openAt 7 (Elevate.run x .one) (.unary SourceProgram.literal .zero) g l

include T in
def objInstanceAt (cg : Proof Δ (canonical g)) (fx : Proof Δ (fixed x))
    (neg : Proof Δ (present g (deny (tagTerm 10 (Elevate.run x .one)))))
    (u : Proof Δ (proofAt P z (cons (deny x) g) l)) : Proof Δ (proofAt P z g (objInstance x g l)) := by
  have e := Restore.cancel fx
  exact Opening.Specialize.object T .zero cg ((Object.global Object.formRules .one x).impElim fx)
    neg (NumberLift.rewrite e fx) (proofMap (mapTwo .nodeCode (tagMap 8 e) (.refl _)) (.refl _) u)

def chooseCtx (c g : Term n) :=
  cons (Part.rep .zero) (liftO (cons existsAt (cons c (liftN g))))

def giveBody (w b c g l : Term n) :=
  let h := targetJoin (covered w) b
  let y := chooseCtx c g
  let f := cons (deny h) y
  AddressCode.witnessN c g
    (Bind.choose (cons c (liftN g))
      (objInstance h y (Descend.fork (covered w) b f
        (noMember w (cons (deny (covered w)) f))
        (keepTree (rawCtx c (deny b) g) (cons (deny b) f) l))))

include S T B N in
def giveAt (cg : Proof Δ (canonical g)) (fb : Proof Δ (fixed b)) (fc : Proof Δ (fixed c))
    (ob : Proof Δ (Inert.fixed (targetJoin (covered w) b))) (nc : Proof Δ (Plain.fixed c))
    (least : Proof Δ (present (liftN (liftO g)) (.unary AuxCode.least w)))
    (pos : Proof Δ (present g (tagTerm 11 c)))
    (neg : Proof Δ (present g (deny (tagTerm 10 (targetJoin (covered w) b)))))
    (u : Proof Δ (proofAt P z (rawCtx c (deny b) g) l)) :
    Proof Δ (proofAt P z g (giveBody w b c g l)) := by
  let a := covered w
  let h := targetJoin a b
  let j := cons c (liftN g)
  let y := chooseCtx c g
  let f := cons (deny h) y
  have fa := coveredFixed (Δ := Δ) w
  have fh := NumberLift.both fa fb
  have cj : Proof Δ (canonical j) := pairCtx fc (numCtx cg)
  have lit := NumberLift.rep (Δ := Δ) .zero
  have cy : Proof Δ (canonical y) := pairCtx lit (objCtx (pairCtx (NumberLift.obj lit) cj))
  have cf : Proof Δ (canonical f) := pairCtx (NumberLift.neg fh) cy
  have hit : Proof Δ (present (cons existsAt j) (deny (tagTerm 10 h))) :=
    presentTail _ (presentTail _ (Inert.memSame neg (Inert.neg (Inert.obj ob))))
  have d := (Swap.objStart (Δ := Δ) (deny (tagTerm 10 h))).eqTrans
    ((Elevate.run8 _ _).eqTrans (tagMap 8 (Elevate.run10 _ _)))
  have r := memTransport (.refl _) d.symmEq (Inert.memO hit)
  refine witnessN N cg fc pos (chooseAt S T B cj
    (objInstanceAt T cy fh (presentTail _ r) (fork S (negJoin (here _ _)) ?_ ?_)))
  · have m := memTransport ((Swap.liftCtx _).impElim cg) (.refl _) least
    have l : Proof Δ (present (liftO (cons existsAt j)) (.unary AuxCode.least w)) :=
      memTransport (objCons _ _) (.refl _) (presentTail _ (memTransport (objCons _ _) (.refl _) (presentTail _ m)))
    have ctx := pairCtx (NumberLift.neg fa) cf
    exact noMemberAt S T B z ctx (markOf ctx (NumberLift.least w)
      (presentTail _ (presentTail _ (presentTail _ l)))) (later _ (later _ (here _ _))) (here _ _)
  · have m : Proof Δ (present (cons existsAt j) c) := presentTail _ (presentHead _ _)
    have p := memTransport (.refl _) ((Swap.objStart _).eqTrans nc).symmEq (Inert.memO m)
    have q : Proof Δ (Travel.sub (Inert.stage g) (liftO (liftN g))) :=
      (mapTwo Lists.included (.refl _) ((Swap.liftCtx _).impElim cg)).eqTrans (included _)
    have sub := objectTail existsAt (objectTail c q)
    exact shrink S cg (pairCtx (NumberLift.neg fb) cf) fc (NumberLift.neg fb)
      (presentTail _ (presentTail _ (presentHead _ _))) (presentTail _ (presentTail _ (presentTail _ p)))
      (presentHead _ _) (Travel.weaken _ (Travel.weaken _ (Travel.weaken _ sub))) u
end Bind
end Descent
end TimeTravelZF.Arithmetic.Certificate.Parameter.ScanTable.LaunchCode.ForEngine.Outer