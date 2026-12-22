import TimeTravelZF.CertificateSessionMinimumSeedProposalOuterMatrix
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

namespace Consistency
open Translation (split leftAt rightAt fromLeft fromRight fromTail)
open SourceProgram.Checked (tagEq pairEq taggedAt pairedAt)
open SourceProgram (literal)
open Inaccessible Inaccessible.Induction
open BodyInduction (Closed holds)
open Quote.Embed (shape embedded)
variable {x y z a b : Term n}

namespace SignedLaw
open Descent (Spec room)
open TupleSyntax (positive transfer unmask mask bothAt zeroMask)
open ArityProgram (atomArity formulaArity)
open SourceProgram.Checked (atomEq sameEq lessEq negEq exEq andEq)
open SourceProgram (formP)
open Aux.Replay.Numeric.Internal.Script.Scan (needLive liveEq)
variable {w d m : Term n}
set_option maxHeartbeats 650000
def raw (x : Term n) := Term.binary AuxCode.signed x .zero
def law (x : Term n) := Formula.eq (form (raw x)) (.binary formP x .zero)
def arg (b : Bool) (x : Term n) := if b then cons .zero x else x
def check (b : Bool) : Program 2 := Test.code (law (arg b (.var 0)))
def spec (b : Bool) : Spec := ⟨positive (if b then atomArity else formulaArity), .proj 0, check b⟩
abbrev atoms := spec true
abbrev forms := spec false
theorem subst (b : Bool) (x w : Term n) :
    (law (arg b (.var 0))).subst (slots x w) = law (arg b x) := by
  cases b <;> simp only [law,form,raw,arg,cons,Formula.subst,Term.subst_binary,Term.subst_zero,
    Term.subst,↓reduceIte,Bool.false_eq_true] <;> rfl
variable {j : Bool}
def write (h : Proof Δ (law (arg j x))) : Proof Δ ((spec j).output w d x) := by
  rw [← subst j x (.unary .succ w)] at h
  exact (mapTwo (check j) (.equation (.proj 0 (slots x d))) (.refl _)).eqTrans
    ((Test.correct _ (.eq _ _)).give h)
def read (h : Proof Δ ((spec j).output w d x)) : Proof Δ (law (arg j x)) := by
  rw [← subst j x (.unary .succ w)]
  exact (Test.correct _ (.eq _ _)).take
    ((mapTwo (check j) (.equation (.proj 0 (slots x d))) (.refl _)).symmEq.eqTrans h)

def same (x y : Term n) : Proof Δ (law (cons .zero (split .zero x y))) := by
  let s := AuxCode.step
  let a := split .zero x y
  have e := MP.right (sourceAt s (cons .zero a) .zero (Δ := Δ))
  have h : Proof Δ (.eq (raw (cons .zero a)) (cons (.numeral 6) (pair x y))) := by
    refine (unfoldAt s _ _).eqTrans (branchHit _ 0 ?_)
    exact takeZero _ _ _ _ (MP.left e) (wrapAt 6 (MP.right e))
  exact (shift h).eqTrans ((form6 x y).eqTrans ((atomEq a .zero).eqTrans (sameEq x y .zero)).symmEq)
def less (x y : Term n) : Proof Δ (law (cons .zero (split .one x y))) := by
  let s := AuxCode.step
  let a := split .one x y
  have e := MP.right (sourceAt s (cons .zero a) .zero (Δ := Δ))
  have h : Proof Δ (.eq (raw (cons .zero a)) (cons (.numeral 7) (pair x y))) := by
    refine (unfoldAt s _ _).eqTrans (branchHit _ 0 ?_)
    exact takeSucc _ _ _ _ (MP.left e) (wrapAt 7 (MP.right e))
  exact (shift h).eqTrans ((form7 x y).eqTrans ((atomEq a .zero).eqTrans (lessEq x y .zero)).symmEq)

def atomNode (m d tag x : Term n) : atoms.Case m d (cons tag x) := by
  refine atoms.dispatch 0 tag x (atoms.unpack 0 x (fun a b _ _ _ => write (j := true) (same a b))) ?_
  refine atoms.dispatch 1 _ x (atoms.unpack 1 x (fun a b _ _ _ => write (j := true) (less a b))) ?_
  exact atoms.impossible (zeroMask (Bounds.overflow Bounds.atomRows _ x))
def atomLocal : atoms.Local :=
  atoms.assemble (zeroMask (Bounds.nullEq Bounds.atomRows)) atomNode
end SignedLaw
end Consistency
end TimeTravelZF.Arithmetic.Certificate.Parameter.ScanTable.LaunchCode.ForEngine.Outer