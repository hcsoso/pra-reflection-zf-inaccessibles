import TimeTravelZF.CertificateSessionMinimumSeedProposalRelatedDescentBudget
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

namespace Budget
open Inaccessible.Induction Inaccessible.Induction.Provenance Restart.Cutoff.Guarded
open Dynamic.Session.PhysicalLaunch.NumberSite.Fabric.Step.Total (Spec)
open BodyInduction (formStep entry difference appTag appPair)
open BodyInduction.Read (args payload allowance top read)
open Translation (split)
variable {m : Term n}

def atomic (b d x : Term n) :
    Proof Δ (.eq (run b d (cons .zero x)) (.unary (ArithmeticTranslation.atomProgram valuePair) x)) := by
  let r := Term.binary .sub b d
  refine (courseEquation formStep _ _).eqTrans ?_
  unfold formStep ArithmeticTranslation.step
  exact hit (BodyInduction.Read.top formStep 0 x r b)
    (unaryComp (ArithmeticTranslation.atomProgram valuePair) _ _ (BodyInduction.Read.payload formStep 0 x r b))

def neg (h : Proof Δ (room b d (cons .one x))) :
    Proof Δ (.eq (run b d (cons .one x)) (cons (.numeral 2) (run b d x))) := by
  let r := Term.binary .sub b d
  have e := BodyInduction.Read.top (Δ := Δ) formStep 1 x r b
  have u := BodyInduction.Read.read (BodyInduction.Read.payload formStep 1 x r b)
    (BodyInduction.Read.allowance formStep _ _ _) (sameLevel h.conjRight (rightBound _ _))
  refine (courseEquation formStep _ _).eqTrans ?_
  unfold formStep ArithmeticTranslation.step
  exact skip 1 e rfl (hit e (binaryComp .nodeCode _ _ _ (constantAt 2 _) u))

def conj (h : Proof Δ (room b d (split (.numeral 2) x y))) :
    Proof Δ (.eq (run b d (split (.numeral 2) x y))
      (split (.numeral 3) (run b d x) (run b d y))) := by
  let r := Term.binary .sub b d
  have e := BodyInduction.Read.top (Δ := Δ) formStep 2 (pair x y) r b
  have p := BodyInduction.Read.payload (Δ := Δ) formStep 2 (pair x y) r b
  have t := BodyInduction.Read.allowance (Δ := Δ) formStep (split (.numeral 2) x y) r b
  have l := BodyInduction.Read.read ((unaryComp .leftCode _ _ p).eqTrans (pairFields.left x y))
    t (sameLevel h.conjRight (Translation.lhsLt _ _ _))
  have k := BodyInduction.Read.read ((unaryComp .rightCode _ _ p).eqTrans (pairFields.right x y))
    t (sameLevel h.conjRight (Translation.rhsLt _ _ _))
  refine (courseEquation formStep _ _).eqTrans ?_
  unfold formStep ArithmeticTranslation.step
  exact skip 1 e rfl (skip 2 e rfl (hit e
    (binaryComp .nodeCode _ _ _ (constantAt 3 _) (binaryComp .pairCode _ _ _ l k))))

def scope (d : Term n) := split .one .zero (.unary .succ d)
def bind (h : Proof Δ (room b d (cons (.numeral 3) x))) :
    Proof Δ (.eq (run b d (cons (.numeral 3) x))
      (cons (.numeral 4) (split (.numeral 3) (scope d) (run b (.unary .succ d) x)))) := by
  let r := Term.binary .sub b d
  let u := cons (.numeral 3) x
  let σ := BodyInduction.Read.args formStep u r b
  have e := BodyInduction.Read.top (Δ := Δ) formStep 3 x r b
  have t := BodyInduction.Read.allowance (Δ := Δ) formStep u r b
  have k := BodyInduction.Read.read (BodyInduction.Read.payload formStep 3 x r b) (unaryComp .pred _ _ t)
    (underBinder h.conjRight (rightBound _ _))
  have f : Proof Δ (.eq (.app (.proj 2) σ) b) := .equation (.proj 2 σ)
  have a := (binaryComp .sub _ _ σ f t).eqTrans (index h.conjLeft)
  have l := (binaryComp .add _ _ σ a (constantAt 1 _)).eqTrans
    ((addSucc d .zero).eqTrans (mapOne .succ (addZero d)))
  have g := binaryComp .nodeCode _ _ σ (constantAt 1 _)
    (binaryComp .pairCode _ _ σ (constantAt 0 _) l)
  have j := k.eqTrans (mapTwo (paramCourse formStep)
    (mapTwo .pairCode (.refl _) (subSucc b d).symmEq) (.refl _))
  refine (courseEquation formStep _ _).eqTrans ?_
  unfold formStep ArithmeticTranslation.step
  exact skip 1 e rfl (skip 2 e rfl (skip 3 e rfl
    (binaryComp .nodeCode _ _ σ (constantAt 4 _) (binaryComp .nodeCode _ _ σ
      (constantAt 3 _) (binaryComp .pairCode _ _ σ g j)))))
end Budget
end Descent
end TimeTravelZF.Arithmetic.Certificate.Parameter.ScanTable.LaunchCode.ForEngine.Outer