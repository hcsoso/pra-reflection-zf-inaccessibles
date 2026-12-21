import TimeTravelZF.CertificateNumeralPayment

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.SourceProgram.Checked
open Program PRLogic PRA Scan Scan.MP
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open Aux.Replay.Numeric.Internal.TreeScan.Travel.Agreement hiding project
open Assembly
open Indexed (X W fetch scan)
variable {n : Nat} {Δ : List (Formula n)}
variable {w v z x y a b : Term n} {s f k : Program 2}

open Translation (lhsLt rhsLt)
open Descent (Spec room)
open Script.Scan (passLive needZero)
open Aux.Replay.Numeric.Internal.Script.Scan (nonzeroTerm liveEq scopeValue needLive)
open TreeScan (boundArity joinValue)
open ArityProgram (termArity atomArity formulaArity)
open TreeScan.Travel.Inputs.Test (correct)
open Bounds (inForm inAtom inTerm)
variable {i m d : Term n}


open Inaccessible.Induction
open Translation (split leftAt rightAt fromLeft fromRight fromTail)
open TupleSyntax (positive transfer unmask mask bothAt zeroMask)
set_option maxHeartbeats 1000000


namespace RankRead
open Template (Row Ambient pairMove)
open Walk (Action)
open AnswerCode.Route.Service (numeralStep)
open Inaccessible.Deduction.Permanent.Merge.Reserve.History (numberSubst)
variable {g p t : Term n}

open ClaimCode.Path (fromEnv)
open ClaimCode.Path.ArithmeticRead (directValid)
open ClaimCode.Matching (headArgs)

open TreeScan (tagTerm joinCode replaceBound extendBound incBound capMax maxBounds)
open TreeScan.Travel.Denials (rank negRank pairRank binderRank)
open TreeScan.Travel.Inputs.Archive.Links (Signature.atom)
open NumeralOrder (bound boundOk liftBound leftMove)
open AllowanceRead (target)
open AnswerCode.Route.Enumeration (costOf costAtom costNeg costBind costPair)
open ClaimCode.Operand (fourOk sixOk)

def grade (x : Term n) := ClaimCode.Path.unary gradeCode x
def claim (a i : Term n) := bound (target i) (grade (value a))
def goal (a : Term n) := claim a (costOf a)
def claimOk (w a i : Term n) : Proof Δ (well w (claim a i)) :=
  boundOk (numeralOk _ _) (appOne gradeCode (valueOk _ _))

def widenLaw : Proof (n := 3) [] (.imp (lower (.var 0) (.var 1))
    (.imp (lower (.var 1) (rank (.var 2))) (lower (.var 0) (rank (.var 2))))) :=
  .impIntro (.impIntro (extendBound (.logical (.premise (.succ .zero))) (.logical (.premise .zero))))

def widen (ctx : Proof Δ (envOk w g)) (le : Proof Δ (lower i d))
    (r : Row Δ w g (claim a d)) : Row Δ w g (claim a i) := by
  have args : ∀ j, Proof Δ (expression w (headArgs (target i) (target d) (value a) j)) :=
    fun j => Fin.cases (numeralOk w i) (Fin.cases (numeralOk w d)
      (Fin.cases (valueOk a w) (fun k => Fin.elim0 k))) j
  let l := Template.Standard.applyFixed (directValid args) (fromEnv ctx) widenLaw
  have out := claimOk (Δ := Δ) w a i
  have mid := arrowOk (claimOk w a d) out
  exact ⟨_,applyRow ctx out (applyRow ctx mid l.check (liftBound ctx le).check) r.check⟩

def negLaw : Proof (n := 3) [] (.imp (.eq (.var 0) (tagTerm 8 (.var 1)))
    (.imp (lower (.var 2) (rank (.var 1))) (lower (.unary .succ (.var 2)) (rank (.var 0))))) := by
  let A := Formula.eq (.var (n := 3) 0) (tagTerm 8 (.var 1))
  let B := lower (.var (n := 3) 2) (rank (.var 1))
  have h : Proof [B,A] A := .logical (.premise (.succ .zero))
  exact .impIntro (.impIntro (replaceBound (.refl _)
    ((mapOne gradeCode h).eqTrans (negRank _)).symmEq (incBound (.logical (.premise .zero)))))

def bindLaw : Proof (n := 3) [] (.imp (.eq (.var 0) (tagTerm 11 (.var 1)))
    (.imp (lower (.var 2) (rank (.var 1))) (lower (.var 2) (rank (.var 0))))) := by
  let A := Formula.eq (.var (n := 3) 0) (tagTerm 11 (.var 1))
  let B := lower (.var (n := 3) 2) (rank (.var 1))
  have h : Proof [B,A] A := .logical (.premise (.succ .zero))
  exact .impIntro (.impIntro (replaceBound (.refl _)
    ((mapOne gradeCode h).eqTrans (binderRank 1 _)).symmEq (.logical (.premise .zero))))

def andLaw : Proof (n := 4) [] (.imp (.eq (.var 0) (joinCode 9 (.var 1) (.var 2)))
    (.imp (lower (.var 3) (rank (.var 1))) (.imp (lower (.var 3) (rank (.var 2)))
      (lower (.var 3) (rank (.var 0)))))) := by
  let A := Formula.eq (.var (n := 4) 0) (joinCode 9 (.var 1) (.var 2))
  let B := lower (.var (n := 4) 3) (rank (.var 1))
  let C := lower (.var (n := 4) 3) (rank (.var 2))
  have h : Proof [C,B,A] A := .logical (.premise (.succ (.succ .zero)))
  exact .impIntro (.impIntro (.impIntro (replaceBound (.refl _)
    ((mapOne gradeCode h).eqTrans (pairRank _ _)).symmEq
    (capMax (.logical (.premise (.succ .zero))) (.logical (.premise .zero))))))

def atomLaw (j : Nat) (le : Proof (n := 3) [] (lower (.numeral 7) (.numeral j))) :
    Proof (n := 3) [] (.imp (.eq (.var 0) (tagTerm j (.var 1))) (lower (.var 2) (rank (.var 0)))) := by
  let A := Formula.eq (.var (n := 3) 0) (tagTerm j (.var 1))
  have h : Proof [A] A := .logical (.premise .zero)
  have e := Signature.atom (replaceBound (.refl _) (Script.Scan.headEq (.numeral j) (.var 1)).symmEq (PRA.under A le))
  exact .impIntro (replaceBound (.refl _) ((mapOne gradeCode h).eqTrans e.conjRight).symmEq
    (TreeScan.fitOfGap (zeroAdd _)))

end RankRead
end TimeTravelZF.Arithmetic.Certificate.SourceProgram.Checked
