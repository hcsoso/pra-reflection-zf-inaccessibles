import TimeTravelZF.CertificateSessionMinimumSeedProposalRelatedDescentRoute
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

structure Next where
  neg {n : Nat} {Δ : List (Formula n)} {s : Term n} :
    Proof Δ (data s) → Proof Δ (tag s 1) → Proof Δ (data (nextNeg s))
  conj {n : Nat} {Δ : List (Formula n)} {s : Term n} :
    Proof Δ (data s) → Proof Δ (tag s 2) →
    Proof Δ (.conj (data (nextConj s (Descend.lhs s))) (data (nextConj s (Descend.rhs s))))
  ex {n : Nat} {Δ : List (Formula n)} {s : Term n} :
    Proof Δ (data s) → Proof Δ (tag s 3) → Proof Δ (data (nextEx s))

structure Connect (P : Program 2) where
  neg {n : Nat} {Δ : List (Formula n)} {s v z : Term n} :
    Proof Δ (data s) → Proof Δ (tag s 1) → Proof Δ (valid P z (nextNeg s) v) →
    Proof Δ (valid P z s (Descend.combineNeg s v))
  conj {n : Nat} {Δ : List (Formula n)} {s v w z : Term n} :
    Proof Δ (data s) → Proof Δ (tag s 2) →
    Proof Δ (valid P z (nextConj s (Descend.lhs s)) v) →
    Proof Δ (valid P z (nextConj s (Descend.rhs s)) w) →
    Proof Δ (valid P z s (Descend.combineConj s v w))

def branch {A : Formula n} (ok : Proof Δ (data s))
    (f : ∀ j : Nat, j < 4 → Proof (tag s j :: Δ) (tag s j) → Proof (tag s j :: Δ) A) :
    Proof Δ A := by
  have e := anyTag ok
  have a := f 0 (by decide) (.logical (.premise .zero))
  have b := f 1 (by decide) (.logical (.premise .zero))
  have c := f 2 (by decide) (.logical (.premise .zero))
  have d := f 3 (by decide) (.logical (.premise .zero))
  refine casesOf e a ?_
  have u := casesOf (P := tag s 2) (Q := tag s 3) (R := A)
    (Δ := .imp (tag s 2).neg (tag s 3) :: Δ) (.logical (.premise .zero))
    ((PRA.under _ (PRA.under _ (.impIntro c))).impElim (.logical (.premise .zero)))
    ((PRA.under _ (PRA.under _ (.impIntro d))).impElim (.logical (.premise .zero)))
  exact casesOf (.logical (.premise .zero))
    ((PRA.under _ (PRA.under _ (.impIntro b))).impElim (.logical (.premise .zero)))
    ((PRA.under _ (PRA.under _ (.impIntro u))).impElim (.logical (.premise .zero)))

def deg {j : Nat} (P : Program 2) (atom binder : Term 3) (t : Proof Δ (tag s j)) :
    Proof Δ (.eq ((driver P atom binder).degree s) (select .zero .one (.numeral 2) .one j)) :=
  degree _ rfl t

def sole (h : Proof Δ (data s)) (e : Proof Δ (.eq ((driver P atom binder).degree s) .zero)) :
    Proof Δ (tag s 0) := by
  refine branch h ?_
  intro j bound t
  have q := (deg P atom binder t).symmEq.eqTrans (PRA.under _ e)
  match j with
  | 0 => exact t
  | 1 | 2 | 3 => exact .absurd (.impElim (.succNotZero _) q)
  | _+4 => omega

def forked (h : Proof Δ (data s))
    (e : Proof Δ (nonzeroTerm ((driver P atom binder).degree s)))
    (g : Proof Δ (nonzeroTerm (.unary .pred ((driver P atom binder).degree s)))) :
    Proof Δ (tag s 2) := by
  refine branch h ?_
  intro j bound t
  have q := deg P atom binder t
  match j with
  | 0 => exact .absurd ((PRA.under _ e).impElim q)
  | 1 | 3 => exact .absurd ((PRA.under _ g).impElim ((mapOne .pred q).eqTrans (predSucc _)))
  | 2 => exact t
  | _+4 => omega

def headRank (x i k g : Term n) :
    Proof Δ (.eq (TupleCode.first (Descend.frame x i k g)) x) :=
  headEq (.refl _)

def enter (N : Next) (h : Proof Δ ((driver P atom binder).active z s))
    (e : Proof Δ (nonzeroTerm ((driver P atom binder).degree s))) :
    let D := driver P atom binder
    Proof Δ (.conj (D.active z (D.left s))
      (Internal.lower (D.pay s) (.unary .succ (.binary .add (D.pay (D.left s)) (D.fee s .zero))))) := by
  let D := driver P atom binder
  refine branch (recover h) ?_
  intro j bound t
  have l := leftChild P atom binder t
  have q := (mapOne .pred (deg P atom binder t))
  have ok := PRA.under (tag s j) (recover h)
  match j with
  | 0 => exact .absurd ((PRA.under _ e).impElim (deg P atom binder t))
  | 1 =>
    have r := (mapOne tailP l).eqTrans (headRank _ _ _ _)
    exact .conjIntro (Driver.activeMap l (allow _ _ _ _ (N.neg ok t)))
      (Driver.costUnary D (replaceBound (.refl _) (mapOne .succ r.symmEq) (tailLt ok))
        (q.eqTrans (predSucc _)))
  | 2 =>
    have a := (mapOne tailP l).eqTrans (headRank _ _ _ _)
    have b := (mapOne tailP (rightChild (Δ := tag s 2 :: Δ) P atom binder s)).eqTrans (headRank _ _ _ _)
    exact .conjIntro (Driver.activeMap l (allow _ _ _ _ (N.conj ok t).conjLeft))
      (Driver.costBinary D (replaceBound (.refl _) (mapOne .succ a.symmEq) (lhsLt ok t))
        (replaceBound (.refl _) (mapOne .succ b.symmEq) (rhsLt ok t))
        (liveEq (q.eqTrans (predSucc _)).symmEq (.succNotZero _)))
  | 3 =>
    have r := (mapOne tailP l).eqTrans (headRank _ _ _ _)
    exact .conjIntro (Driver.activeMap l (allow _ _ _ _ (N.ex ok t)))
      (Driver.costUnary D (replaceBound (.refl _) (mapOne .succ r.symmEq) (tailLt ok))
        (q.eqTrans (predSucc _)))
  | _+4 => omega
end Descent
end TimeTravelZF.Arithmetic.Certificate.Parameter.ScanTable.LaunchCode.ForEngine.Outer