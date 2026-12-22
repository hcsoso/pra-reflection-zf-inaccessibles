import TimeTravelZF.CertificateSessionMinimumSeedProposalRelatedDescentBooks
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

namespace Seed

def bound (x d i : Term n) := Opening.now .row x d i
def readyRows (x d : Term n) := Opening.guard .row Opening.always .zero x d
def retain (x d a i : Term n) :=
  Formula.imp (readyRows x d) (.imp (Internal.lower d i)
    (.imp (present (bound x d i) a) (present (bound x d .zero) a)))
theorem readyRowsSub (x d : Term n) (σ : Fin n → Term m) :
    (readyRows x d).subst σ = readyRows (x.subst σ) (d.subst σ) := by
  simp only [readyRows,Opening.guard,Opening.focus,Opening.baseOf,Opening.frame,Opening.C,Opening.R,Evaluation.raw,
    AddressCode.pack,AddressCode.quoted,TupleCode.ctx,TupleCode.first,rest,present,Part.below,
    Formula.subst,Term.subst_ternary,Term.subst_binary,Term.subst_unary,Term.subst_zero,Term.subst_one]
theorem boundSub (x d i : Term n) (σ : Fin n → Term m) :
    (bound x d i).subst σ = bound (x.subst σ) (d.subst σ) (i.subst σ) := by
  simp only [bound,Opening.now,Opening.frame,CodeValidity.state,TupleCode.ctx,rest,TupleCode.first,
    Term.subst_binary,Term.subst_unary]
theorem retainSub (x d a i : Term n) (σ : Fin n → Term m) :
    (retain x d a i).subst σ =
      retain (x.subst σ) (d.subst σ) (a.subst σ) (i.subst σ) := by
  simp only [retain,readyRowsSub,boundSub,Internal.lower,present,Formula.subst,Term.subst_binary,
    Term.subst_one,Term.subst_zero]

def step (h : Proof Δ (retain x d a i)) : Proof Δ (retain x d a (.unary .succ i)) := by
  let A := readyRows x d
  let B := Internal.lower d (.unary .succ i)
  let C := present (bound x d (.unary .succ i)) a
  have p : Proof (C :: B :: A :: Δ) A := .logical (.premise (.succ (.succ .zero)))
  have b : Proof (C :: B :: A :: Δ) B := .logical (.premise (.succ .zero))
  have c : Proof (C :: B :: A :: Δ) C := .logical (.premise .zero)
  have e := (Opening.locate .row p b).child
  have z := ((PRA.under C (PRA.under B (PRA.under A h))).impElim p).impElim (withinPrev b)
  exact .impIntro (.impIntro (.impIntro (z.impElim (memTransport e (.refl _)
    (presentTail _ (presentTail _ c))))))

def all (x d a i : Term n) : Proof Δ (retain x d a i) := by
  let A := retain (rise x) (rise d) (rise a) (.var 0)
  have h : Proof Δ (.all A) := by
    refine .induction A (.imp (.conj (.eq _ _) (.conj (.eq _ _) (.eq _ _)))
      (.imp (.eq _ _) (.imp (.eq _ _) (.eq _ _)))) ?_ ?_
    · simp only [A,Formula.instantiate,retainSub,dropRise,Term.subst,Fin.cases_zero]
      exact .impIntro (.impIntro (.impIntro (.logical (.premise .zero))))
    · simp only [A,atSuccessor,retainSub,stepRise,Term.subst,Fin.cases_zero]
      exact .impIntro (step (.logical (.premise .zero)))
  simpa only [A,Formula.instantiate,retainSub,dropRise,Term.subst,Fin.cases_zero] using Proof.allElim i h

def collect (x d i : Term n) :=
  Formula.imp (readyRows x d) (.imp (Internal.lower d i) (rows i (bound x d .zero)))
theorem collectSub (x d i : Term n) (σ : Fin n → Term m) :
    (collect x d i).subst σ = collect (x.subst σ) (d.subst σ) (i.subst σ) := by
  simp only [collect,readyRowsSub,rowsSub,boundSub,Internal.lower,Formula.subst,Term.subst_binary,Term.subst_zero]

def collectStep (h : Proof Δ (collect x d i)) : Proof Δ (collect x d (.unary .succ i)) := by
  let A := readyRows x d
  let B := Internal.lower d (.unary .succ i)
  have p : Proof (B :: A :: Δ) A := .logical (.premise (.succ .zero))
  have b : Proof (B :: A :: Δ) B := .logical (.premise .zero)
  have e := (Opening.locate .row p b).child
  have z := ((PRA.under B (PRA.under A h)).impElim p).impElim (withinPrev b)
  have t := ((all x d (Part.rep i) i).impElim p).impElim (withinPrev b)
  exact .impIntro (.impIntro (rowPut z (t.impElim (memTransport e (.refl _) (presentHead _ _)))))

def collectAll (x d i : Term n) : Proof Δ (collect x d i) := by
  let A := collect (rise x) (rise d) (.var 0)
  have h : Proof Δ (.all A) := by
    refine .induction A (.imp (.conj (.eq _ _) (.conj (.eq _ _) (.eq _ _)))
      (.imp (.eq _ _) (.imp (.eq _ _) .falsum))) ?_ ?_
    · simp only [A,Formula.instantiate,collectSub,dropRise,Term.subst,Fin.cases_zero]
      exact .impIntro (.impIntro (Prefix.start _ _))
    · simp only [A,atSuccessor,collectSub,stepRise,Term.subst,Fin.cases_zero]
      exact .impIntro (collectStep (.logical (.premise .zero)))
  simpa only [A,Formula.instantiate,collectSub,dropRise,Term.subst,Fin.cases_zero] using Proof.allElim i h

def gathered (h : Proof Δ (readyRows x d)) : Proof Δ (rows d (Opening.frame (CodeValidity.state .row x d))) :=
  rowMove (.refl _) (Opening.frameMap (mapTwo (TupleCode.run Part.row.down)
    (subZero d).symmEq (.refl _))) (((collectAll x d d).impElim h).impElim (withinSelf d))
end Seed
end Descent
end TimeTravelZF.Arithmetic.Certificate.Parameter.ScanTable.LaunchCode.ForEngine.Outer