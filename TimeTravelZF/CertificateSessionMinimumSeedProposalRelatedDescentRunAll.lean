import TimeTravelZF.CertificateSessionMinimumSeedProposalRelatedDescentStep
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

theorem free (D : Driver) (p d x : Term n) : QuantifierFree (D.running p d x) := by
  repeat' first | apply QuantifierFree.conj | apply QuantifierFree.imp | exact .falsum | exact .eq _ _

theorem runSub (D : Driver) (p d x : Term n) (σ : Fin n → Term m) :
    (D.running p d x).subst σ = D.running (p.subst σ) (d.subst σ) (x.subst σ) := by
  simp only [running,visit,done,sound,active,valid,want,owed,pay,stack,Traversal.push,Traversal.pop,
    Internal.lower,TupleCode.first,rest,cons,fst,snd,Formula.neg,Formula.subst,
    Term.subst_ternary,Term.subst_binary,Term.subst_unary,Term.subst_one,Term.subst_zero]

theorem runInputs (D : Driver) (p d x : Term n) :
    (D.running (.var 0) (.var 1) (.var 2)).subst (Scan.inputs p d x) = D.running p d x := by
  rw [runSub]
  rfl

def transport (h : Proof Δ (D.running p d x)) (ed : Proof Δ (.eq d a)) (ex : Proof Δ (.eq x b)) :
    Proof Δ (D.running p a b) := by
  rw [← runInputs] at h ⊢
  exact Annotation.transport (D.free _ _ _) (Fin.cases (.refl _) (Fin.cases ed (Fin.cases ex
    (fun i => Fin.elim0 i)))) h

def clock (D : Driver) (p i : Term n) :=
  D.running p (.binary .sub (D.pay (snd p)) i)
    (.binary (TupleCode.run D.f.step) i (Traversal.push (snd p) .zero))

def invariant (D : Driver) (p i : Term n) := Formula.imp (D.active (fst p) (snd p)) (D.clock p i)

theorem invSub (D : Driver) (p i : Term n) (σ : Fin n → Term m) :
    (D.invariant p i).subst σ = D.invariant (p.subst σ) (i.subst σ) := by
  simp only [invariant,clock,Formula.subst,runSub,active,fst,snd,Traversal.push,cons,pay,
    Term.subst_binary,Term.subst_unary,Term.subst_zero,Term.subst_one]

def initial (h : Proof Δ (D.active (fst p) (snd p))) : Proof Δ (D.clock p .zero) := by
  have e := D.empty (Δ := Δ) p
  have b := ((mapTwo .add (.refl (D.pay (snd p))) (getOwed e)).eqTrans (addZero _)).eqTrans (subZero _).symmEq
  exact visiting (Sequence.base _ _) (.conjIntro (firstAt e) (.conjIntro (getWant e).symmEq
    (.conjIntro h (withinOf ((addZero _).eqTrans b)))))

def runAll (C : D.Protocol) (p i : Term n) : Proof Δ (D.invariant p i) := by
  let A := D.invariant (rise p) (.var 0)
  have h : Proof Δ (.all A) := by
    refine .induction A (.imp (.eq _ _) (free _ _ _ _)) ?_ ?_
    · simp only [A,Formula.instantiate,invSub,dropRise,Term.subst,Fin.cases_zero]
      exact .impIntro (initial (.logical (.premise .zero)))
    · simp only [A,atSuccessor,invSub,stepRise,Term.subst,Fin.cases_zero]
      refine .impIntro (.impIntro ?_)
      exact transport (advance C (p := rise p) (d := .binary .sub (D.pay (snd (rise p))) (.var 0))
        (x := .binary (TupleCode.run D.f.step) (.var 0) (Traversal.push (snd (rise p)) .zero))
        (.impElim (.logical (.premise (.succ .zero))) (.logical (.premise .zero)))) (subSucc _ _).symmEq (Sequence.next _ _ _).symmEq
  simpa only [A,Formula.instantiate,invSub,dropRise,Term.subst,Fin.cases_zero] using Proof.allElim i h
end Driver
end Descent
end TimeTravelZF.Arithmetic.Certificate.Parameter.ScanTable.LaunchCode.ForEngine.Outer