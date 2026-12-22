import TimeTravelZF.CertificateSessionMinimumSeedProposalOuterNext
import TimeTravelZF.CertificateSessionMinimumSeedNumberMigrationQuoteCompile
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

namespace Evaluation
variable {a b c w g x y z : Term n}
open Indexed (fetch W)

def initial := rightCode.apply₁ (rightCode.apply₁ (rightCode.apply₁ W))
def advance := Program.comp template.programOf
  (.cons (MP.lhs Indexed.X)
    (.cons Target.raw (.cons W (.cons (fetch Target.raw W) .nil))))
def step := ifZero.apply₃ Indexed.X initial advance
def code (p z : Term n) := Term.binary (Indexed.scan step) p z

def nil (z : Term n) : Proof Δ (.eq (code .zero z) (base z)) := by
  let σ := env step .zero z
  have a := depthAt (Δ := Δ) step .zero z
  have b := unaryComp .rightCode _ σ (unaryComp .rightCode _ σ (unaryComp .rightCode _ σ a))
  exact (unfoldAt step .zero z).eqTrans ((ternaryComp .ifZero _ _ _ σ
    (sourceAt step .zero z) b (.refl (.app advance σ))).eqTrans (zeroBranch _ _))

def part (d p z : Term n) :
    Proof Δ (.eq (code (cons d p) z) (.app template.programOf (args d p z (code p z)))) := by
  let σ := env step (cons d p) z
  have a := sourceAt (Δ := Δ) step (cons d p) z
  have b : Proof Δ (.eq (.app advance σ) (.app template.programOf (args d p z (code p z)))) := by
    refine Proof.replaceArgs (.equation (.comp _ _ _)) ?_
    exact Fin.cases (MP.left a) (Fin.cases (MP.right a) (Fin.cases (depthAt _ _ _)
      (Fin.cases (Translation.fromTail _ _ _ _) (fun i => Fin.elim0 i))))
  exact (unfoldAt step _ z).eqTrans ((ternaryComp .ifZero _ _ _ σ
    (a.eqTrans (nodeEq _ _)) (.refl (.app initial σ)) b).eqTrans (succBranch _ _ _))

def start (z : Term n) :=
  Formula.conj (good z) (checked (base z) (width z) (ctx z)
    (eval (root z) (node z) (left z) (right z) (val z)))
def law (p z : Term n) := Formula.imp (start z) (need p z (code p z))
theorem lawSub (p z : Term n) :
    (law (.var 0) (.var 1)).subst (slots p z) = law p z := by
  simp only [law,start,need,good,checked,seq,expression,symbolOk,envOk,cons,out,eval,apply3,appCode,equals,
    width,ctx,node,left,right,root,val,base,fst,snd,Route.follow,SourceProgram.Checked.AllowanceRead.target,
    code,Formula.subst,Term.subst_binary,Term.subst_unary,Term.subst_zero,Term.subst_one,numberSubst,Term.subst]
  rfl

def prove (p z : Term n) : Proof Δ (law p z) := by
  refine AnswerCode.Route.Plan.inductionOn law ?_ lawSub ?_ ?_ p z
  · have a : ∀ z : Term 2, QuantifierFree (good z) :=
      fun _ => .conj (.eq _ _) (.conj (.eq _ _) (.conj (.eq _ _) (.conj (.eq _ _) (.eq _ _))))
    exact .imp (.conj (a _) (.eq _ _)) (.conj (a _) (.eq _ _))
  · intro j Γ z
    have h : Proof (start z :: Γ) (start z) := .logical (.premise .zero)
    have e : Proof (start z :: Γ) (.eq (.binary PathCode.travel .zero (root z)) (root z)) :=
      (foldNil (.proj 0) _ _).eqTrans (.equation (.proj 0 _))
    refine .impIntro (.conjIntro h.conjLeft ((mapOne (course Base.proofStep) (nil z)).eqTrans
      (h.conjRight.eqTrans ?_)))
    exact mapTwo .nodeCode (.refl _) (mapTwo .nodeCode (.refl _)
      (move _ _ _ e.symmEq (Route.nil _).symmEq))
  · intro j Γ d p z ih
    have h : Proof (start z :: Γ) (start z) := .logical (.premise .zero)
    exact .impIntro (.conjIntro h.conjLeft ((mapOne (course Base.proofStep) (part d p z)).eqTrans
      (execute d ((PRA.under _ ih).impElim h))))

end Evaluation
end TimeTravelZF.Arithmetic.Certificate.Parameter.ScanTable.LaunchCode.ForEngine.Outer