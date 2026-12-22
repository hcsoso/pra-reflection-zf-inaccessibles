import TimeTravelZF.CertificateSessionMinimumSeedScannerRoot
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

open RootCode (application arguments)
open Template.Unfold (finish skip hit symbol vector arity mapped applyRead)
open Base.Equations (result rows)
open Template (Row)
variable {g₀ : Term n}

def argv (w : Term n) := Term.binary arguments w w
def tail (w i : Term n) := Term.binary arguments (.binary .sub w i) w
def reference (i : Term n) := cons .zero i

def tailNext (lt : Proof Δ (lower w (.unary .succ i))) :
    Proof Δ (.eq (tail w i) (cons (reference i) (tail w (.unary .succ i)))) := by
  let y := Term.binary .sub w (.unary .succ i)
  have e : Proof Δ (.eq (.binary .add (.unary .succ y) i) w) :=
    (succAdd y i).eqTrans ((mapOne .succ (addComm y i)).eqTrans ((succAdd i y).symmEq.eqTrans lt))
  have a := (mapTwo .sub e.symmEq (.refl _)).eqTrans (cancelFirst _ _)
  exact (mapTwo arguments (posDiff lt) (.refl _)).eqTrans ((RootCode.advance y w).eqTrans
    (mapTwo .nodeCode (mapTwo .nodeCode (.refl _) a) (.refl _)))

def reaches (w i : Term n) := Formula.imp (lower w i) (suffixAt i (argv w) (tail w i))

def advance (w i : Term n) :
    Proof Δ (.imp (reaches w i) (reaches w (.unary .succ i))) := by
  let Γ := lower w (.unary .succ i) :: reaches w i :: Δ
  have lt : Proof Γ (lower w (.unary .succ i)) := assumeEq
  have prev : Proof Γ (reaches w i) := .logical (.premise (.succ .zero))
  exact .impIntro (.impIntro (suffixNext ((prev.impElim (withinPrev lt)).eqTrans (tailNext lt))))

def reach (w i : Term n) : Proof Δ (reaches w i) := by
  let A := reaches (rise w) (.var 0)
  have h : Proof Δ (.all A) := by
    refine .induction A (.imp (.eq _ _) (.eq _ _)) ?_ ?_
    · simp only [A,reaches,lower,suffixAt,argv,tail,Formula.instantiate,Formula.subst,
        Term.subst_binary,dropRise,Term.subst,Fin.cases_zero]
      exact .impIntro ((suffixZero _).eqTrans (mapTwo arguments (subZero w).symmEq (.refl _)))
    · simp only [A,reaches,lower,suffixAt,argv,tail,atSuccessor,Formula.subst,
        Term.subst_binary,stepRise,Term.subst,Fin.cases_zero]
      exact advance _ _
  simpa only [A,reaches,lower,suffixAt,argv,tail,Formula.instantiate,Formula.subst,
    Term.subst_binary,Term.subst_unary,dropRise,Term.subst,Fin.cases_zero] using Proof.allElim i h

def resultProj (lt : Proof Δ (lower w (.unary .succ i))) :
    Proof Δ (.eq (.binary result (RootCode.application w (out (reference i)) w) .one) (reference i)) := by
  let v := argv w
  let f := out (reference i)
  have e := (Template.Unfold.symbol (Δ := Δ) w f v 1).eqTrans (literal i)
  have drop := ((reach w i).impElim (withinPrev lt)).eqTrans (tailNext lt)
  have cell := (binaryComp Base.drop _ _ _ (MP.right e) (Template.Unfold.vector w f v 1)).eqTrans drop
  exact finish (j := 1) (skip (by decide : 0 < 1) (hit (MP.left e) (MP.left cell)))

def call (w x : Term n) := RootCode.application w (out x) w

def resultApp (w a b x : Term n) :
    Proof Δ (.eq (.binary result (call w (appCode a b x)) (.numeral 2))
      (appCode a b (mapped w (argv w) (arg x)))) := by
  let f := out (appCode a b x)
  let v := argv w
  have h := (Template.Unfold.symbol (Δ := Δ) w f v 2).eqTrans (Checked.application a b x)
  have e := MP.right h
  have r := MP.right e
  have p := binaryComp rows _ _ _ (MP.right r) (pairAt (arity w f v 2) (Template.Unfold.vector w f v 2))
  exact finish (j := 2) (skip (by decide : 0 < 2) (skip (by decide : 1 < 2)
    (hit (MP.left h) (applyRead (MP.left e) (MP.left r) p))))

def projectionRow (ctx : Proof Δ (envOk w g₀)) (lt : Proof Δ (lower w (.unary .succ i))) :
    Row Δ w g₀ (equals (call w (reference i)) (reference i)) :=
  ⟨_,equationRow ctx (RootCode.applyOk (valid (variableOk lt)) 0) (variableOk lt) (resultProj lt)⟩

end TimeTravelZF.Arithmetic.Certificate.CompileTerm.Checked
