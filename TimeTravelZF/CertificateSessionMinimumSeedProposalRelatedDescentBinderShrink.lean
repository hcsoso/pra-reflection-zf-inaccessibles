import TimeTravelZF.CertificateSessionMinimumSeedProposalRelatedDescentBinderMember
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

def numCtx (h : Proof Δ (canonical g)) : Proof Δ (canonical (liftN g)) := (NumberLift.liftCtx g).impElim h
def objCtx (h : Proof Δ (canonical g)) : Proof Δ (canonical (liftO g)) := (Object.liftCtx g).impElim h
def stageCtx (h : Proof Δ (canonical g)) : Proof Δ (canonical (Inert.stage g)) := numCtx (objCtx h)
def rawOk (h : Proof Δ (canonical g)) (fa : Proof Δ (fixed a)) (fb : Proof Δ (fixed b)) :
    Proof Δ (canonical (rawCtx a b g)) :=
  pairCtx (NumberLift.rep _) (pairCtx fa (pairCtx fb (stageCtx h)))

def included (g : Term n) : Proof Δ (Travel.sub g g) :=
  (Travel.diagonalLaw.prove Travel.diagonalRules g .zero .zero).conjLeft

def objectTail (a : Term n) (h : Proof Δ (Travel.sub g (liftO f))) :
    Proof Δ (Travel.sub g (liftO (cons a f))) :=
  (mapTwo Lists.included (.refl _) (objCons a f)).eqTrans (Travel.weaken _ h)
def numberTail (a : Term n) (h : Proof Δ (Travel.sub g (liftN f))) :
    Proof Δ (Travel.sub g (liftN (cons a f))) :=
  (mapTwo Lists.included (.refl _) (numberCons a f)).eqTrans (Travel.weaken _ h)
def shrink (cg : Proof Δ (canonical g)) (cf : Proof Δ (canonical f))
    (fa : Proof Δ (fixed a)) (fb : Proof Δ (fixed b))
    (p : Proof Δ (present f (Part.rep .zero))) (u : Proof Δ (present f a)) (v : Proof Δ (present f b))
    (sub : Proof Δ (Travel.sub (Inert.stage g) f)) (t : Proof Δ (proofAt P z (rawCtx a b g) l)) :
    Proof Δ (proofAt P z f (keepTree (rawCtx a b g) f l)) :=
  keep S ((mapTwo Lists.included (rawOk cg fa fb) cf).eqTrans
    (Travel.subCons (memberBridge p) (Travel.subCons (memberBridge u) (Travel.subCons (memberBridge v) sub)))) t

def raisedNumber (h : Proof Δ (Plain.fixed c)) (m : Proof Δ (present g (deny (tagTerm 11 c)))) :
    Proof Δ (present (Inert.stage g) (deny (tagTerm 11 (NumberFormula.D c .one)))) := by
  have o : Proof Δ (.eq (.unary LiftNumber.obj (deny (tagTerm 11 c))) (deny (tagTerm 11 c))) :=
    (Swap.objStart _).eqTrans ((Elevate.run8 _ _).eqTrans (tagMap 8 ((Elevate.run11 _ _).eqTrans (tagMap 11 h))))
  have r := memTransport (.refl _) o.symmEq (Inert.memO m)
  have e := (Inert.start (Δ := Δ) (deny (tagTerm 11 c))).eqTrans
    ((NumberLift.lift8 _ _).eqTrans (tagMap 8 (NumberLift.lift11 _ _)))
  exact memTransport (.refl _) e.symmEq (Inert.memN r)

def numInstance (c g l : Term n) :=
  Opening.Specialize.openAt 9 (NumberFormula.D c .one) (Consistency.num variableZero) g l

include T in
def numInstanceAt (cg : Proof Δ (canonical g)) (fc : Proof Δ (fixed c))
    (neg : Proof Δ (present g (deny (tagTerm 11 (NumberFormula.D c .one)))))
    (u : Proof Δ (proofAt P z (cons (deny c) g) l)) : Proof Δ (proofAt P z g (numInstance c g l)) := by
  have e := Instantiation.cancelN fc
  exact Opening.Specialize.number T cg (NumberLift.formLift .one fc) (NumberLift.variableAt _) neg
    (NumberLift.rewrite e fc) (proofMap (mapTwo .nodeCode (tagMap 8 e) (.refl _)) (.refl _) u)
end Bind
end Descent
end TimeTravelZF.Arithmetic.Certificate.Parameter.ScanTable.LaunchCode.ForEngine.Outer