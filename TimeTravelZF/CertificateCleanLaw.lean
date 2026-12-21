import TimeTravelZF.CertificatePageTransport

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
set_option maxHeartbeats 1800000


namespace CleanRead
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

namespace Build
open TreeScan.Travel (fst snd pair)
open ClaimCode.Path.ArithmeticRead.Traverse (call callEq five)
open ClaimCode.Path.ArithmeticRead.Logic.Machine.Denied (arity exactWidth)
open ClaimCode.Path.ArithmeticRead.Logic (Atomic.parts Atomic.tagLimit)
open Script.Scan (scopeValue)
open Descent (bump bumpZero bumpNext normalize give take)
open Target (choose)
variable {e s q : Term n}


open ObjectWalk
open ClaimCode.Path.ArithmeticRead (direct)
def width (e : Term n) := fst (fst e)
def context (e : Term n) := snd (fst e)
def board (e : Term n) := fst (snd e)
def leftEnv (e : Term n) := fst (snd (snd e))
def rightEnv (e : Term n) := snd (snd (snd e))
def ready (e : Term n) := Formula.conj (envOk (width e) (context e))
  (.conj (expression (width e) (board e))
    (.conj (expression (width e) (leftEnv e)) (expression (width e) (rightEnv e))))

def args (e v : Term n) : Fin 4 → Term n :=
  Fin.cases v (Fin.cases (board e) (Fin.cases (leftEnv e) (Fin.cases (rightEnv e) Fin.elim0)))

def checkAt (v s x y : Term n) := Joint.valid v v s x y
def schemaAt : Formula 4 := checkAt (.var 0) (.var 1) (.var 2) (.var 3)
def goal (e a : Term n) := Pattern.form (fun _ => args e (value a)) schemaAt

def goalOk (h : Proof Δ (ready e)) (a : Term n) : Proof Δ (well (width e) (goal e a)) := by
  have u := h.conjRight
  have v : ∀ j, Proof Δ (expression (width e) (args e (value a) j)) :=
    fun j => Fin.cases (valueOk a _) (Fin.cases u.conjLeft
      (Fin.cases u.conjRight.conjLeft (Fin.cases u.conjRight.conjRight (fun k => Fin.elim0 k)))) j
  exact Pattern.formProof (directValid v).valid schemaAt

def align {r : Term n} (h : Proof Δ (.eq v r))
    (clean : Proof Δ (checkAt r s x y)) : Proof Δ (checkAt v s x y) :=
  .conjIntro (NumericBridge.changeCompare h.symmEq h.symmEq clean.conjLeft)
    (NumericBridge.changeCompare h.symmEq h.symmEq clean.conjRight)

def atomLaw (j : Nat) (lo : 5 < j) (hi : j < 8) :
    Proof (n := 5) [] (.imp (.eq (.var 0) (tagTerm j (.var 1)))
      (checkAt (.var 0) (.var 2) (.var 3) (.var 4))) :=
  .impIntro (align (r := tagTerm j (.var 1)) (.logical (.premise .zero))
    (.conjIntro (makeNumberAtom j lo hi _ _ _ _ _) (makeNumberAtom j lo hi _ _ _ _ _)))

def negLaw : Proof (n := 5) [] (.imp (.eq (.var 0) (tagTerm 8 (.var 1)))
    (.imp (checkAt (.var 1) (.var 2) (.var 3) (.var 4))
      (checkAt (.var 0) (.var 2) (.var 3) (.var 4)))) := by
  let A := Formula.eq (.var (n := 5) 0) (tagTerm 8 (.var 1))
  let B := checkAt (.var (n := 5) 1) (.var 2) (.var 3) (.var 4)
  have h : Proof [B,A] B := .logical (.premise .zero)
  exact .impIntro (.impIntro (align (r := tagTerm 8 (.var 1)) (.logical (.premise (.succ .zero)))
    (.conjIntro (Pass.negate h.conjLeft) (Pass.negate h.conjRight))))

def exLaw : Proof (n := 5) [] (.imp (.eq (.var 0) (tagTerm 11 (.var 1)))
    (.imp (checkAt (.var 1) (.var 2) (.var 3) (.var 4))
      (checkAt (.var 0) (.var 2) (.var 3) (.var 4)))) := by
  let A := Formula.eq (.var (n := 5) 0) (tagTerm 11 (.var 1))
  let B := checkAt (.var (n := 5) 1) (.var 2) (.var 3) (.var 4)
  have h : Proof [B,A] B := .logical (.premise .zero)
  exact .impIntro (.impIntro (align (r := tagTerm 11 (.var 1)) (.logical (.premise (.succ .zero)))
    (.conjIntro (Pass.quantifyNumber h.conjLeft) (Pass.quantifyNumber h.conjRight))))

def pairLaw : Proof (n := 6) [] (.imp (.eq (.var 0) (joinCode 9 (.var 1) (.var 2)))
    (.imp (checkAt (.var 1) (.var 3) (.var 4) (.var 5))
      (.imp (checkAt (.var 2) (.var 3) (.var 4) (.var 5))
        (checkAt (.var 0) (.var 3) (.var 4) (.var 5))))) := by
  let A := Formula.eq (.var (n := 6) 0) (joinCode 9 (.var 1) (.var 2))
  let B := checkAt (.var (n := 6) 1) (.var 3) (.var 4) (.var 5)
  let C := checkAt (.var (n := 6) 2) (.var 3) (.var 4) (.var 5)
  have l : Proof [C,B,A] B := .logical (.premise (.succ .zero))
  have r : Proof [C,B,A] C := .logical (.premise .zero)
  exact .impIntro (.impIntro (.impIntro (align (r := joinCode 9 (.var 1) (.var 2))
    (.logical (.premise (.succ (.succ .zero))))
    (.conjIntro (Pass.combine l.conjLeft r.conjLeft) (Pass.combine l.conjRight r.conjRight)))))

end Build
end CleanRead
end TimeTravelZF.Arithmetic.Certificate.SourceProgram.Checked
