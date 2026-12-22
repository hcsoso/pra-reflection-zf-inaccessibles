import TimeTravelZF.CertificateSessionMinimumSeedProposalRelatedDescentSeed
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

def run (b d x : Term n) := entry formStep x (.binary .sub b d) b
def room (b d x : Term n) := Formula.conj (Internal.lower b d) (Internal.lower (.binary .sub b d) x)
def fits (m d x : Term n) :=
  Formula.conj (nonzeroTerm (.unary formulaArity x)) (.conj (room (fst m) d x) (room (snd m) d x))
def law (m d x : Term n) := Formula.imp (fits m d x) (.eq (run (fst m) d x) (run (snd m) d x))
def spec : Spec := ⟨Test.code (law (.var 0) (.var 1) (.var (n := 3) 2))⟩

theorem plain : QuantifierFree (law (.var 0) (.var 1) (.var (n := 3) 2)) :=
  .imp (.conj (.imp (.eq _ _) .falsum) (.conj (.conj (.eq _ _) (.eq _ _))
    (.conj (.eq _ _) (.eq _ _)))) (.eq _ _)
theorem sub (m d x : Term n) :
    (law (.var 0) (.var 1) (.var 2)).subst (Scan.inputs m d x) = law m d x := by
  simp only [law,fits,room,Internal.lower,run,BodyInduction.entry,pair,fst,snd,nonzeroTerm,Formula.neg,Formula.subst,
    Term.subst_binary,Term.subst_unary,Term.subst_zero,Term.subst]
  rfl
def write (h : Proof Δ (law m d x)) : Proof Δ (spec.claim m d x) := by
  rw [← sub] at h
  exact (Test.correct (Scan.inputs m d x) plain).give h
def take (h : Proof Δ (spec.claim m d x)) : Proof Δ (law m d x) := by
  rw [← sub]
  exact (Test.correct (Scan.inputs m d x) plain).take h

def plainRoom (h : Proof Δ (Internal.lower r x)) (d : Term n) :
    Proof Δ (room (.binary .add r d) d x) :=
  .conjIntro (withinOf (addComm _ _)) (replaceBound (cancelAdd _ _).symmEq (.refl _) h)
def small (h : Proof Δ (room b d x)) (lt : Proof Δ (Internal.lower x (.unary .succ y))) :
    Proof Δ (room b d y) :=
  .conjIntro h.conjLeft (withinPrev (extendBound h.conjRight lt))
def deeper (h : Proof Δ (room b d x)) (lt : Proof Δ (Internal.lower x (.unary .succ y))) :
    Proof Δ (room b (.unary .succ d) y) := by
  have l := extendBound h.conjRight lt
  have a := (succAdd _ _).symmEq.eqTrans l
  have f := (mapTwo .add (.refl d) a).eqTrans h.conjLeft
  exact .conjIntro (withinOf ((succAdd _ _).eqTrans ((addSucc _ _).symmEq.eqTrans f)))
    (replaceBound (subSucc _ _).symmEq (.refl _) (prevAllowance l))

def index (h : Proof Δ (Internal.lower b d)) : Proof Δ (.eq (.binary .sub b (.binary .sub b d)) d) :=
  (mapTwo .sub h.symmEq (.refl _)).eqTrans (cancelAdd _ _)

variable {ρ : Fin 3 → Term n} {p q u : Program 3} {j : Nat}
def skip (k : Nat) (e : Proof Δ (.eq (.app p ρ) (.numeral j))) (hk : k-j = 0)
    (h : Proof Δ (.eq (.app u ρ) x)) :
    Proof Δ (.eq (.app (ifLt p (constNat 3 k) q u) ρ) x) := by
  have f := (binaryComp .sub _ _ ρ (constantAt k _) e).eqTrans (difference k j)
  rw [hk] at f
  exact takeZero _ _ _ ρ f h

def hit (e : Proof Δ (.eq (.app p ρ) (.numeral j))) (h : Proof Δ (.eq (.app q ρ) x)) :
    Proof Δ (.eq (.app (ifLt p (constNat 3 (j+1)) q u) ρ) x) := by
  have f := (binaryComp .sub _ _ ρ (constantAt (j+1) _) e).eqTrans (difference (j+1) j)
  rw [Nat.add_sub_cancel_left] at f
  exact takeSucc _ _ _ ρ (i := .zero) f h

end Budget
end Descent
end TimeTravelZF.Arithmetic.Certificate.Parameter.ScanTable.LaunchCode.ForEngine.Outer