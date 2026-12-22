import TimeTravelZF.CertificateSessionMinimumSeedProposalOuterAddress
import TimeTravelZF.CertificateSessionMinimumSeedScannerEngineAssemble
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

namespace TreeSyntax
open Inaccessible.Induction Inaccessible.Induction.Provenance
open Restart.Cutoff.Guarded
open Script.Scan (nonzeroTerm liveEq)
open Transfer Aux Aux.Replay
open SourceProgram (tagged paired literal)
open Translation (lhsLt rhsLt fromLeft fromRight fromTail)
open Indexed (W fetch scan)
open Verify.Grammar (tagOk pairOk literalOk fixedLit fixedNum)
open Verify (gate)
variable {x y a b d : Term n} {p q s : Program 2}

open OpenCode (Part)
open TupleCode (rest stack run)
open Sequence (headEq restEq)
open CodeValidity (saved backEq)
variable (part : Part)
def returning (x d t i : Term n) :=
  let y := CodeValidity.reverse part x d t i
  Formula.conj (.eq (rest y) (stack (CodeValidity.state part x (.binary .sub d i)))) (ok (TupleCode.first y))

def advance (h : Proof Δ (returning part x d t i)) (lt : Proof Δ (Internal.lower d (.unary .succ i))) :
    Proof Δ (returning part x d t (.unary .succ i)) := by
  let j := Term.binary .sub d (.unary .succ i)
  have a := h.conjLeft.eqTrans ((mapOne headP (mapOne headP (mapOne headP
    (mapTwo (TupleCode.run part.down) (posDiff lt) (.refl _))))).eqTrans (saved part x j))
  have step := (Sequence.next (Δ := Δ) Part.back i (cons t (stack (CodeValidity.state part x d)))).eqTrans (backEq _)
  have op := Verify.Grammar.move (headEq (headEq a)) (instruction part _ _)
  exact .conjIntro ((restEq step).eqTrans (restEq a))
    (Verify.Grammar.move (headEq step) (cellOk _ op h.conjRight))

def law (x d t i : Term n) :=
  Formula.imp (ok t) (.imp (Internal.lower d i) (returning part x d t i))

theorem lawSub (σ : Fin n → Term m) :
    (law part x d t i).subst σ = law part (x.subst σ) (d.subst σ) (t.subst σ) (i.subst σ) := by
  simp only [law,ok,Verify.Grammar.valid,Term.subst_zero,Internal.lower,returning,CodeValidity.reverse,CodeValidity.state,TupleCode.first,rest,stack,cons,Formula.subst,
    Term.subst_binary,Term.subst_unary,Term.subst_one,numberSubst]

def beginAt (x d t : Term n) : Proof Δ (law part x d t .zero) := by
  let Γ := Internal.lower d .zero :: ok t :: Δ
  have e := Sequence.base (Δ := Γ) Part.back (cons t (stack (CodeValidity.state part x d)))
  have l := mapOne headP (mapOne headP (mapOne headP
    (mapTwo (TupleCode.run part.down) (subZero (Δ := Γ) d).symmEq (.refl x))))
  exact .impIntro (.impIntro (.conjIntro ((restEq e).eqTrans l)
    (Verify.Grammar.move (headEq e) (.logical (.premise (.succ .zero))))))

def stepAt (h : Proof Δ (law part x d t i)) : Proof Δ (law part x d t (.unary .succ i)) := by
  let H := Internal.lower d (.unary .succ i)
  let Γ := H :: ok t :: Δ
  have lt : Proof Γ H := assumeEq
  have a := ((PRA.under H (PRA.under (ok t) h)).impElim (.logical (.premise (.succ .zero)))).impElim
    (withinPrev lt)
  exact .impIntro (.impIntro (advance part a lt))

def runAt (x d t i : Term n) : Proof Δ (law part x d t i) := by
  let A := law part (rise x) (rise d) (rise t) (.var 0)
  have h : Proof Δ (.all A) := by
    refine .induction A (.imp (.eq _ _) (.imp (.eq _ _) (.conj (.eq _ _) (.eq _ _)))) ?_ ?_
    · simp only [A,Formula.instantiate,lawSub,dropRise,Term.subst,Fin.cases_zero]
      exact beginAt part _ _ _
    · simp only [A,atSuccessor,lawSub,stepRise,Term.subst,Fin.cases_zero]
      exact .impIntro (stepAt part (.logical (.premise .zero)))
  simpa only [A,Formula.instantiate,lawSub,dropRise,Term.subst,Fin.cases_zero] using Proof.allElim i h

variable {Γ : List (Formula 2)} {u : Term 2}
def resume (i b g : Term 2) (h : Proof Γ (ok u)) : Proof Γ (ok (part.resume i b g u)) :=
  (((runAt part (cons i (cons b (cons g .zero))) i u i).impElim h).impElim (withinSelf _)).conjRight

open OpenCode (base rowsTerm payloadTerm start numbersCtx objectsCtx rowsCtx middle obj neg)
def assemble (h : Proof Γ (ok u)) : Proof Γ (ok (OpenCode.assemble u)) :=
  resume .number (.var 0) OpenCode.base start
    (resume .object Uniform.width rowsTerm numbersCtx
      (resume .row (.var 0) payloadTerm objectsCtx
        (unpackOk OpenCode.least OpenCode.rest rowsCtx (unpackOk obj neg middle h))))

end TreeSyntax
end TimeTravelZF.Arithmetic.Certificate.Parameter.ScanTable.LaunchCode.ForEngine.Outer