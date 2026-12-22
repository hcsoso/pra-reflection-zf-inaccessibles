import TimeTravelZF.CertificateSessionMinimumSeedProposalRelatedDescentAssemble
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

namespace Swap
open Inaccessible.Induction Inaccessible.Induction.Provenance Restart.Cutoff.Guarded
open Dynamic.Session.PhysicalLaunch.NumberSite.Fabric.Step.Total (Spec)
open Aux Aux.Replay
open Translation (split)
open Opening (R C Rmap Cmap)
open Elevate (Miss run joinMap tagMap)
open NumberLift (fixed body parts head rewrite canonical renameCtx pairCtx unpairCtx)
variable {m g : Term n}

variable {o : Term n}

def law (d o x : Term n) := Formula.imp (fixed x)
  (.eq (Elevate.run (NumberLift.lifted x d) o) (NumberLift.lifted (Elevate.run x o) d))
def inner : Spec := ⟨Test.code (law (.var 0) (.var 1) (.var 2) (n := 3))⟩
theorem plain : QuantifierFree (law (.var (n := 3) 0) (.var 1) (.var 2)) := .imp (.eq _ _) (.eq _ _)
theorem lawSub (d o x : Term n) :
    (law (.var 0) (.var 1) (.var 2)).subst (Scan.inputs d o x) = law d o x := by
  simp only [law,NumberLift.fixed,R,Evaluation.raw,AddressCode.quoted,Elevate.run,NumberLift.lifted,
    Formula.subst,Term.subst_ternary,Term.subst_unary,Term.subst_binary,Term.subst_one,Term.subst_zero,Term.subst]
  rfl
def write (h : Proof Δ (law d o x)) : Proof Δ (inner.claim d o x) := by
  rw [← lawSub] at h
  exact (Test.correct (Scan.inputs d o x) plain).give h
def read (h : Proof Δ (inner.claim d o x)) : Proof Δ (law d o x) := by
  rw [← lawSub]
  exact (Test.correct (Scan.inputs d o x) plain).take h

def outer : Spec := ⟨(Test.code inner.template).apply₂ (.proj 2) (.proj 1)⟩
def openEq (m d x : Term n) :
    Proof Δ (.eq (.ternary outer.check m d x) (.binary (Test.code inner.template) x d)) :=
  binaryComp (Test.code inner.template) _ _ (Scan.inputs m d x) (.equation (.proj 2 _)) (.equation (.proj 1 _))
def openRead (h : Proof Δ (outer.claim m d x)) : Proof Δ (inner.onIndex x d) := by
  rw [← inner.instanceEq]
  exact (Test.correct (slots x d) inner.plain).take ((openEq m d x).symmEq.eqTrans h)
def openWrite (m : Term n) (h : Proof Δ (inner.onIndex x d)) : Proof Δ (outer.claim m d x) := by
  rw [← inner.instanceEq] at h
  exact (openEq m d x).eqTrans ((Test.correct (slots x d) inner.plain).give h)
def key (x d o : Term n) := WidthScan.key (WidthScan.key x o) d
def get (h : Proof Δ (outer.claim m d (WidthScan.key x o))) : Proof Δ (law d o x) :=
  read (inner.atKey (inner.encode (openRead h)))
def prior (h : Proof Δ (outer.prior i m)) (lt : Proof Δ (Internal.lower i (.unary .succ (key x d o)))) :
    Proof Δ (law d o x) :=
  get (outer.usePrior h lt)
def Case (m d o x : Term n) := ∀ {Γ : List (Formula n)},
  Proof Γ (outer.prior (key x d o) m) → Proof Γ (inner.claim d o x)
def keyMap (d : Term n) (e : Proof Δ (.eq x y)) :
    Proof Δ (.eq (WidthScan.key x d) (WidthScan.key y d)) :=
  mapTwo .pairCode e (mapTwo .add e (mapTwo .add e (.refl _)))
def change (e : Proof Δ (.eq x y)) (h : Proof Δ (outer.prior (key x d o) m)) (r : Case m d o y) :
    Proof Δ (inner.claim d o x) :=
  (mapThree inner.check (.refl _) (.refl _) e).eqTrans (r
    (liveEq (mapTwo (Prefix.before outer.test) (keyMap d (keyMap o e)) (.refl m)) h))

def inductionRule (r : ∀ {n : Nat} (m d o x : Term n), Case m d o x) : outer.Local := by
  intro n Δ m d x h
  apply openWrite
  refine .impIntro ?_
  let a := Arithmetic.Certificate.Descent.source x
  let b := Arithmetic.Certificate.Descent.depth x
  let H := Formula.eq (.binary Indexed.address a b) x
  have e := (assumeEq : Proof (H :: Δ) H).symmEq.eqTrans (Assembly.addressEq a b)
  exact r m d b a (liveEq (mapTwo (Prefix.before outer.test) (keyMap d e) (.refl _)) (PRA.under H h))
end Swap
end Descent
end TimeTravelZF.Arithmetic.Certificate.Parameter.ScanTable.LaunchCode.ForEngine.Outer