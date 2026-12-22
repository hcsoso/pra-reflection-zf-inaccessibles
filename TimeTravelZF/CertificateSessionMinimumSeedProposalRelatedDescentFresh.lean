import TimeTravelZF.CertificateSessionMinimumSeedProposalRelatedDescentInert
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
open Elevate (joinMap tagMap)
open NumberLift (lifted action)
namespace Inert

open TreeScan.Travel.Agreement.ProofTree.Path.Retain.Related
open AddressCode (liftO liftN)

def stage (g : Term n) := liftN (liftO g)
def rawCtx (a b g : Term n) := cons (Part.rep .zero) (cons a (cons b (stage g)))

def memO (e : Proof Δ (present g a)) : Proof Δ (present (liftO g) (.unary LiftNumber.obj a)) :=
  memTransport (TreeScan.imageEq _ _).symmEq (.refl _) (TreeScan.mapMember _ e)
def memN (e : Proof Δ (present g a)) : Proof Δ (present (liftN g) (.unary LiftNumber.number a)) :=
  memTransport (TreeScan.imageEq _ _).symmEq (.refl _) (TreeScan.mapMember _ e)
def memSame (e : Proof Δ (present g a)) (v : Proof Δ (fixed a)) : Proof Δ (present (liftN g) a) :=
  memTransport (.refl _) ((start a).eqTrans v).symmEq (memN e)
def leastMem (h : Proof Δ (present g (.unary AuxCode.least k))) :
    Proof Δ (present (stage g) (.unary AuxCode.least (.unary .succ k))) :=
  memSame (memTransport (.refl _) (leastStep k).symmEq (memO h)) (least _)

def shiftRep (i j : Term n) :
    Proof Δ (.eq (.unary LiftNumber.number (Terms.rep (tagTerm 0 i) j))
      (Terms.rep (tagTerm 0 (.unary .succ i)) j)) := by
  have e := (NumberFormula.bumped (Δ := Δ) i .zero).eqTrans
    (tagMap 0 (Rename.shiftFree .zero (fitOfGap (zeroAdd i))))
  exact (start _).eqTrans ((NumberLift.lift10 _ _).eqTrans (tagMap 10
    ((NumberLift.lift9 _ _ _).eqTrans (joinMap 9
      ((NumberLift.lift5 _ _ _).eqTrans (joinMap 5 e (.refl _))) (same _ _)))))

def rowMem (h : Proof Δ (present g (Part.rep i))) :
    Proof Δ (present (stage g) (Part.rep (.unary .succ i))) := by
  have a := memTransport (.refl _) (Consistency.rawRep i .zero).symmEq h
  have b := memTransport (.refl _) (Terms.liftRep (NumberLift.variableAt i) i).symmEq (memO a)
  exact memTransport (.refl _) ((Consistency.rawRep _ _).eqTrans (shiftRep _ _).symmEq) (memN b)

theorem rawSub (a b g : Term n) (σ : Fin n → Term m) :
    (rawCtx a b g).subst σ = rawCtx (a.subst σ) (b.subst σ) (g.subst σ) := by
  simp only [rawCtx,stage,liftO,liftN,cons,Part.rep,Term.subst_binary,Term.subst_zero]

def nextRows (a b : Term n) (h : Proof Δ (rows k g)) :
    Proof Δ (rows (.unary .succ k) (rawCtx a b g)) := by
  let A := Formula.imp (rows (.var 0) (rise g))
    (rows (.unary .succ (.var 0)) (rawCtx (rise a) (rise b) (rise g)))
  have r : Proof Δ (.all A) := by
    refine .induction A (.imp (.imp (.eq _ _) .falsum) (.imp (.eq _ _) .falsum)) ?_ ?_
    · simp only [A,Formula.instantiate,Formula.subst,rowsSub,rawSub,Term.subst_unary,dropRise,
        Term.subst,Fin.cases_zero]
      exact .impIntro (rowPut (Prefix.start rowTest _) (presentHead _ _))
    · simp only [A,atSuccessor,Formula.subst,rowsSub,rawSub,Term.subst_unary,stepRise,
        Term.subst,Fin.cases_zero]
      refine .impIntro (.impIntro (rowPut (.impElim (.logical (.premise (.succ .zero)))
        (Prefix.previous rowTest (.logical (.premise .zero)))) ?_))
      exact presentTail _ (presentTail _ (presentTail _
        (rowMem (rowGet (.logical (.premise .zero)) (withinSelf _)))))
  have y := Proof.allElim k r
  simp only [A,Formula.instantiate,Formula.subst,rowsSub,rawSub,Term.subst_unary,dropRise,
    Term.subst,Fin.cases_zero] at y
  exact y.impElim h

def newParams (h : Proof Δ (parameters k g)) (u : Proof Δ (NumberLift.fixed a)) (v : Proof Δ (NumberLift.fixed b)) :
    Proof Δ (parameters (.unary .succ k) (rawCtx a b g)) :=
  .conjIntro (pairCtx (NumberLift.rep _) (pairCtx u (pairCtx v
    ((NumberLift.liftCtx _).impElim ((Object.liftCtx _).impElim h.conjLeft)))))
    (.conjIntro (presentTail _ (presentTail _ (presentTail _ (leastMem h.conjRight.conjLeft))))
      (nextRows _ _ h.conjRight.conjRight))
end Inert
end Descent
end TimeTravelZF.Arithmetic.Certificate.Parameter.ScanTable.LaunchCode.ForEngine.Outer