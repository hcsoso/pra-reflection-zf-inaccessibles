import TimeTravelZF.CertificateSessionMinimumSeedProposalRelatedDescentCanonical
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

def equalLive {m : Nat} {σ : Fin m → Term n} {f g : Program m}
    (u : Proof Δ (nonzeroTerm (.app (equalP f g) σ))) :
    Proof Δ (.eq (.app (equalP f g) σ) .one) := by
  have e := Orient.equalEq (Δ := Δ) (u := f) (v := g) (xs := σ) (.refl _) (.refl _)
  have y := liveEq e u
  have b := Driver.chooseZero (Script.Scan.needZero y) (.ternary .ifZero (.binary .sub (.app f σ) (.app g σ)) .one .zero) .zero
  exact e.eqTrans (b.eqTrans (Driver.chooseZero (Script.Scan.needZero (liveEq b y)) _ _))

theorem rowSub (i g : Term n) :
    (present (.var 1) (Part.rep (.var 0))).subst (slots i g) = present g (Part.rep i) := by
  simp only [present,Part.rep,Formula.subst,Term.subst_binary,Term.subst_zero,Term.subst_one,Term.subst]
  rfl

def rowGet (h : Proof Δ (rows k g)) (le : Proof Δ (Internal.lower k (.unary .succ i))) :
    Proof Δ (present g (Part.rep i)) := by
  have e := Prefix.get rowTest h le
  rw [← rowSub]
  exact (Test.correct _ (.eq _ _)).take (equalLive (σ := slots i g) e)

def rowPut (h : Proof Δ (rows i g)) (e : Proof Δ (present g (Part.rep i))) :
    Proof Δ (rows (.unary .succ i) g) := by
  rw [← rowSub] at e
  exact Prefix.append rowTest h
    (liveEq ((Test.correct _ (.eq _ _)).give e).symmEq (.succNotZero _))

def rowMove (ek : Proof Δ (.eq k i)) (eg : Proof Δ (.eq g a)) (h : Proof Δ (rows i a)) :
    Proof Δ (rows k g) := liveEq (mapTwo (Prefix.before rowTest) ek eg).symmEq h

theorem rowsSub (k g : Term n) (σ : Fin n → Term m) :
    (rows k g).subst σ = rows (k.subst σ) (g.subst σ) := by
  simp only [rows,Prefix.below,Prefix.holds,nonzeroTerm,Formula.neg,Formula.subst,
    Term.subst_binary,Term.subst_zero]

def prependRows (a : Term n) (h : Proof Δ (rows k g)) : Proof Δ (rows k (cons a g)) := by
  let A := Formula.imp (rows (.var 0) (rise g)) (rows (.var 0) (cons (rise a) (rise g)))
  have r : Proof Δ (.all A) := by
    refine .induction A (.imp (.imp (.eq _ _) .falsum) (.imp (.eq _ _) .falsum)) ?_ ?_
    · simp only [A,Formula.instantiate,Formula.subst,rowsSub,cons,Term.subst_binary,dropRise,
        Term.subst,Fin.cases_zero]
      exact .impIntro (Prefix.start rowTest _)
    · simp only [A,atSuccessor,Formula.subst,rowsSub,cons,Term.subst_binary,stepRise,
        Term.subst,Fin.cases_zero]
      refine .impIntro (.impIntro (rowPut (.impElim (.logical (.premise (.succ .zero)))
        (Prefix.previous rowTest (.logical (.premise .zero)))) ?_))
      exact presentTail _ (rowGet (.logical (.premise .zero)) (withinSelf _))
  have y := Proof.allElim k r
  simp only [A,Formula.instantiate,Formula.subst,rowsSub,cons,Term.subst_binary,dropRise,
    Term.subst,Fin.cases_zero] at y
  exact y.impElim h

def prepend (a : Term n) (e : Proof Δ (NumberLift.fixed a)) (h : Proof Δ (parameters k g)) :
    Proof Δ (parameters k (cons a g)) :=
  .conjIntro (pairCtx e h.conjLeft) (.conjIntro (presentTail a h.conjRight.conjLeft)
    (prependRows a h.conjRight.conjRight))

def parametersMap (ek : Proof Δ (.eq k i)) (eg : Proof Δ (.eq g a)) (h : Proof Δ (parameters i a)) :
    Proof Δ (parameters k g) :=
  .conjIntro (renameCtx eg h.conjLeft) (.conjIntro (memTransport eg (mapOne AuxCode.least ek) h.conjRight.conjLeft)
    (rowMove ek eg h.conjRight.conjRight))

def dataMap (e : Proof Δ (.eq (TupleCode.first s) x)) (i : Proof Δ (.eq (widthAt s) k))
    (d : Proof Δ (.eq (localCtx s) g)) (l : Proof Δ (.eq (pos s (TupleCode.first s)) a))
    (r : Proof Δ (.eq (opp s (TupleCode.first s)) b)) (h : Proof Δ (dataAt k x g a b)) :
    Proof Δ (data s) :=
  .conjIntro ((mapTwo Uniform.scopeTest i e).eqTrans h.conjLeft)
    (.conjIntro (parametersMap i d h.conjRight.conjLeft)
      (.conjIntro (memTransport d l h.conjRight.conjRight.conjLeft)
        (memTransport d (mapTwo .nodeCode (.refl _) r) h.conjRight.conjRight.conjRight)))
end Descent
end TimeTravelZF.Arithmetic.Certificate.Parameter.ScanTable.LaunchCode.ForEngine.Outer