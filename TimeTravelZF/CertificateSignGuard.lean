import TimeTravelZF.CertificateSignCases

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


namespace SignRead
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

def ready (e : Term n) := envOk (fst e) (snd e)
def done (e a p : Term n) := Assembly.checked p (fst e) (snd e) (goal a)
def Guard (e a : Term n) := Formula.conj (ready e) (inForm (arity a) a)

theorem subGoal {m : Nat} (σ : Fin n → Term m) :
    (goal a).subst σ = goal (a.subst σ) := by
  unfold goal signed
  let D := Provenance.Frozen.signs (.var (n := 1) 0)
  refine (Pattern.substForm σ (fun _ => singleton (value a)) D).trans
    (congrArg (fun τ : Pattern.Slots m 1 => Pattern.form τ D)
      (show Pattern.replace σ (fun _ => singleton (value a)) = (fun _ => singleton (value (a.subst σ))) from ?_))
  funext d i
  refine Fin.cases ?_ (fun j => Fin.elim0 j) i
  simp only [Pattern.replace,singleton,Fin.cases_zero,value,appCode,cons,
    numberSubst,Term.subst_binary,Term.subst_unary,Term.subst_zero,Term.subst_one]

theorem subDone {m : Nat} (σ : Fin n → Term m) :
    (done e a p).subst σ = done (e.subst σ) (a.subst σ) (p.subst σ) := by
  simp only [done,Assembly.checked,seq,cons,subGoal,fst,snd,Formula.subst,
    Term.subst_binary,Term.subst_unary]

theorem subGuard {m : Nat} (σ : Fin n → Term m) :
    (Guard e a).subst σ = Guard (e.subst σ) (a.subst σ) := by
  simp only [Guard,ready,envOk,fst,snd,inForm,arity,Bounds.valid,Bounds.fitsWidth,nonzeroTerm,
    Formula.neg,scopeValue,Formula.subst,Term.subst_ternary,Term.subst_unary,
    Term.subst_binary,Term.subst_zero,Term.subst_one]

def sameInput (e a b : Term n) :=
  Guard e (cons .zero (split (.numeral 0) a b))

def sameRow (h : Proof Δ (sameInput e a b)) :
    Row Δ (fst e) (snd e) (goal (cons .zero (split (.numeral 0) a b))) :=
  equalCase h.conjLeft h.conjRight

def lessInput (e a b : Term n) :=
  Guard e (cons .zero (split (.numeral 1) a b))

def lessRow (h : Proof Δ (lessInput e a b)) :
    Row Δ (fst e) (snd e) (goal (cons .zero (split (.numeral 1) a b))) :=
  lessCase h.conjLeft h.conjRight

def negativeInput (e a p : Term n) :=
  Formula.conj (Guard e (cons .one a)) (done e a p)

def negativeRow (h : Proof Δ (negativeInput e a p)) :
    Row Δ (fst e) (snd e) (goal (cons .one a)) :=
  negativeCase h.conjLeft.conjLeft h.conjLeft.conjRight ⟨_,h.conjRight⟩

def existsAtInput (e a p : Term n) :=
  Formula.conj (Guard e (cons (.numeral 3) a)) (done e a p)

def existsAtRow (h : Proof Δ (existsAtInput e a p)) :
    Row Δ (fst e) (snd e) (goal (cons (.numeral 3) a)) :=
  binderCase h.conjLeft.conjLeft h.conjLeft.conjRight ⟨_,h.conjRight⟩

def bothInput (e a p b q : Term n) :=
  Formula.conj (Guard e (split (.numeral 2) a b)) (.conj (done e a p) (done e b q))

def bothRow (h : Proof Δ (bothInput e a p b q)) :
    Row Δ (fst e) (snd e) (goal (split (.numeral 2) a b)) :=
  pairCase h.conjLeft.conjLeft h.conjLeft.conjRight ⟨_,h.conjRight.conjLeft⟩ ⟨_,h.conjRight.conjRight⟩

end Build

end SignRead
end TimeTravelZF.Arithmetic.Certificate.SourceProgram.Checked
