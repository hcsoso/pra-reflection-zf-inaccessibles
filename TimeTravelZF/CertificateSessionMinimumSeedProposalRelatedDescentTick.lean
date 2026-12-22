import TimeTravelZF.CertificateSessionMinimumSeedProposalRelatedDescentFrame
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


namespace Driver
variable {D : Driver}
open Sequence (headEq restEq)

def tickEq (f : Traversal.Rules) (x : Term n) :
    Proof Δ (.eq (.unary f.step x) (f.tick x)) := by
  have e := termEq (Δ := Δ) (Fin.cases x Fin.elim0) (f.tick (.var 0))
  simp only [Traversal.Rules.tick,Traversal.Rules.start,Traversal.Rules.resume,Traversal.Rules.instruction,
    Traversal.choose,Traversal.pop,Traversal.push,TupleCode.first,rest,cons,Term.subst_binary,
    Term.subst_unary,Term.subst_ternary,Term.subst_zero,Term.subst_one,Term.subst] at e
  exact e

def tickVisit (f : Traversal.Rules) (s k : Term n) :
    Proof Δ (.eq (.unary f.step (Traversal.push s k)) (f.start s k)) := by
  let x := Traversal.push s k
  have e := restEq (Δ := Δ) (.refl (cons (Term.zero (n := n)) (cons s k)))
  have a := headEq e
  have b := restEq e
  have start := chooseZero (headEq (Δ := Δ) (.refl (cons (Term.zero (n := n)) (cons s k))))
    (f.start (TupleCode.first (rest x)) (rest (rest x)))
    (f.resume (TupleCode.first (rest x)) (rest (rest x)))
  refine (tickEq f x).eqTrans (start.eqTrans ?_)
  exact mapThree .ifZero (mapOne f.degree a)
    (mapTwo .nodeCode (.refl _) (mapTwo .nodeCode (mapThree f.merge a (.refl _) (.refl _)) b))
    (mapTwo .nodeCode (.refl _) (mapTwo .nodeCode (mapOne f.left a)
      (mapTwo .nodeCode (mapTwo .nodeCode a (.refl _)) b)))

def tickPop (f : Traversal.Rules) (v k : Term n) :
    Proof Δ (.eq (.unary f.step (Traversal.pop v k)) (f.resume v k)) := by
  let x := Traversal.pop v k
  have e := restEq (Δ := Δ) (.refl (cons (Term.one (n := n)) (cons v k)))
  have a := headEq e
  have b := restEq e
  have s := mapOne tailP (mapOne tailP b)
  have r := mapOne headP (mapOne tailP b)
  have t := mapOne headP b
  have z : Proof Δ (nonzeroTerm (TupleCode.first x)) :=
    liveEq (headEq (.refl (cons .one (cons v k)))).symmEq (.succNotZero _)
  refine (tickEq f x).eqTrans ((chooseLive z _ _).eqTrans ?_)
  exact mapThree .ifZero b
    (mapTwo .nodeCode (.refl _) (mapTwo .nodeCode a (.refl _)))
    (mapThree .ifZero r
      (mapThree .ifZero (mapOne .pred (mapOne f.degree s))
        (mapTwo .nodeCode (.refl _) (mapTwo .nodeCode (mapThree f.merge s a (.refl _)) t))
        (mapTwo .nodeCode (.refl _) (mapTwo .nodeCode (mapOne f.right s)
          (mapTwo .nodeCode (mapTwo .nodeCode s (mapOne .succ a)) t))))
      (mapTwo .nodeCode (.refl _) (mapTwo .nodeCode (mapThree f.merge s (mapOne .pred r) a) t)))

def again (f : Traversal.Rules) (v s a k : Term n) :=
  Traversal.choose a
    (Traversal.choose (.unary .pred (.unary f.degree s))
      (Traversal.pop (f.instruction s v .zero) k)
      (Traversal.push (.unary f.right s) (cons (cons s (.unary .succ v)) k)))
    (Traversal.pop (f.instruction s (.unary .pred a) v) k)

def tickFrame (f : Traversal.Rules) (v h k : Term n) :
    Proof Δ (.eq (.unary f.step (Traversal.pop v (cons h k)))
      (again f v (TupleCode.first h) (rest h) k)) := by
  have b := headEq (Δ := Δ) (.refl (cons h k))
  have s := mapOne tailP b
  have r := mapOne headP b
  have t := restEq (Δ := Δ) (.refl (cons h k))
  have z : Proof Δ (nonzeroTerm (cons h k)) :=
    liveEq (nodeEq h k).symmEq (.succNotZero _)
  refine (tickPop f _ _).eqTrans ((chooseLive z _ _).eqTrans ?_)
  exact mapThree .ifZero r
    (mapThree .ifZero (mapOne .pred (mapOne f.degree s))
      (mapTwo .nodeCode (.refl _) (mapTwo .nodeCode (mapThree f.merge s (.refl _) (.refl _)) t))
      (mapTwo .nodeCode (.refl _) (mapTwo .nodeCode (mapOne f.right s)
        (mapTwo .nodeCode (mapTwo .nodeCode s (.refl _)) t))))
    (mapTwo .nodeCode (.refl _) (mapTwo .nodeCode (mapThree f.merge s (mapOne .pred r) (.refl _)) t))

def pad (f : Traversal.Rules) (v : Term n) :
    Proof Δ (.eq (.unary f.step (Traversal.pop v .zero)) (Traversal.pop v .zero)) :=
  (tickPop _ _ _).eqTrans (chooseZero (.refl _) _ _)
end Driver
end Descent
end TimeTravelZF.Arithmetic.Certificate.Parameter.ScanTable.LaunchCode.ForEngine.Outer