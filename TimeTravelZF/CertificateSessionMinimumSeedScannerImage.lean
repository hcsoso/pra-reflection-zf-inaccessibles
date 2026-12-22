import TimeTravelZF.CertificateSessionMinimumSeedScannerProjection
import TimeTravelZF.CertificateRouteInduction
set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.CompileTerm.Checked
open Program PRLogic PRA Scan Scan.MP Assembly
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open TreeScan.Travel.Agreement hiding project
open Script.Scan (nonzeroTerm liveEq needLive needOne)
open Indexed (X W fetch scan)
open Descent (source depth normalize give take)
open TreeScan.Travel.Inputs.Test (correct)
variable {n : Nat} {Δ : List (Formula n)} {x y z a b w m i d v : Term n}
variable {s f g : Program 2}
set_option maxHeartbeats 650000
open Lifting (appShape appParts appBound termCases classify count listEq listTail moveCount)

open Template.Unfold (mapped)
open Template (Row)

def image (w x : Term n) := mapped w (argv w) (arg x)

def imageNil (w : Term n) : Proof Δ (.eq (image w .zero) .zero) :=
  (mapTwo Base.Equations.rows empty (.refl _)).eqTrans (Template.Unfold.empty w _)

def imageCons (w x y : Term n) :
    Proof Δ (.eq (image w (cons x y)) (cons (call w x) (image w y))) :=
  (mapTwo Base.Equations.rows (child x y) (.refl _)).eqTrans (Template.Unfold.grow w _ _ _)

def lengths (x w : Term n) :=
  Formula.imp (nonzeroTerm (count x w)) (.eq (count (image w x) w) (count x w))

theorem lengthsSub (x w : Term n) :
    (lengths (.var 0) (.var 1)).subst (slots x w) = lengths x w := by
  simp only [lengths,count,nonzeroTerm,Formula.neg,counted,image,argv,mapped,arg,cons,
    Formula.subst,Term.subst_binary,Term.subst_unary,Term.subst_zero,Term.subst]
  rfl

def imageLength (x w : Term n) : Proof Δ (lengths x w) := by
  refine AnswerCode.Route.Plan.inductionOn lengths
    (.imp (.imp (.eq _ _) .falsum) (.eq _ _)) lengthsSub ?_ ?_ x w
  · intro j Γ d
    exact .impIntro (moveCount d (imageNil d))
  · intro j Γ a b d ih
    let H := nonzeroTerm (count (cons a b) d)
    have h := liveEq (listEq (Δ := H :: Γ) a b d) (.logical (.premise .zero))
    have l := needOne h
    have r := listTail h
    have e := (PRA.under H ih).impElim r
    have next := Lifting.listSucc (RootCode.applyOk (valid l) 0) (liveEq e.symmEq r)
    exact .impIntro ((moveCount d (imageCons d a b)).eqTrans
      (next.eqTrans ((mapOne .succ e).eqTrans (Lifting.listSucc l r).symmEq)))

def imageOk (h : Proof Δ (argsOk w x a)) : Proof Δ (argsOk w (image w x) a) :=
  ((imageLength x w).impElim (liveEq h.symmEq (.succNotZero _))).eqTrans h

def appRow {g₀ : Term n} (ctx : Proof Δ (envOk w g₀))
    (ok : Proof Δ (expression w (appCode a b x))) :
    Row Δ w g₀ (equals (call w (appCode a b x)) (appCode a b (image w x))) :=
  ⟨_,equationRow ctx (RootCode.applyOk (valid ok) 0)
    (applicationOk (appParts ok).conjLeft (imageOk (appParts ok).conjRight)) (resultApp w a b x)⟩
end TimeTravelZF.Arithmetic.Certificate.CompileTerm.Checked
