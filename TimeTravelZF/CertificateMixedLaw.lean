import TimeTravelZF.CertificateMixedCompare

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


namespace MixedRead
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

open TreeScan.Travel.Inputs.Archive TreeScan.Travel.Inputs.Archive.Links
open TreeScan.Travel (mapped)
open CleanRead.Build (width context board leftEnv rightEnv ready args)
variable {f g : Term n}

theorem riseSub (a : Term n) : rise a = a.subst (Term.var ∘ Fin.succ) := by
  unfold rise
  rw [← Term.subst_var (a.rename Fin.succ),Term.subst_rename]

theorem shiftTag (a b : Term n) (j : Nat) :
    (Formula.eq a (tagTerm j b)).weaken = .eq (rise a) (tagTerm j (rise b)) := by
  change Formula.eq (rise a) (rise (tagTerm j b)) = _
  rw [riseSub (tagTerm j b),tagTerm,Term.subst_binary,numberSubst,← riseSub]
  rfl

theorem shiftPair (a b c : Term n) :
    (Formula.eq a (joinCode 9 b c)).weaken = .eq (rise a) (joinCode 9 (rise b) (rise c)) := by
  rw [joinCode,shiftTag,riseSub (.binary .pairCode b c),Term.subst_binary,← riseSub,← riseSub]
  rfl

def schemaAt : Formula 4 := checkAt (.var 0) (.var 1) (.var 2) (.var 3)
def goal (e a : Term n) := Pattern.form (direct (CleanRead.Build.args e (value a))) schemaAt

def goalOk (h : Proof Δ (ready e)) (a : Term n) : Proof Δ (well (width e) (goal e a)) := by
  have u := h.conjRight
  have v : ∀ j, Proof Δ (expression (width e) (CleanRead.Build.args e (value a) j)) :=
    fun j => Fin.cases (valueOk a _) (Fin.cases u.conjLeft
      (Fin.cases u.conjRight.conjLeft (Fin.cases u.conjRight.conjRight (fun k => Fin.elim0 k)))) j
  exact Pattern.formProof (directValid v).valid schemaAt


def atomLaw (j : Nat) (lo : 5 < j) (hi : j < 8) :
    Proof (n := 5) [] (.imp (.eq (.var 0) (tagTerm j (.var 1)))
      (checkAt (.var 0) (.var 2) (.var 3) (.var 4))) := by
  cases j with
  | zero => omega
  | succ j =>
    refine .impIntro (.allIntro ?_)
    simp only [List.map,shiftTag]
    exact atomPair (j := j) lo hi (a := rise (.var (n := 5) 1)) assumeEq

def negLaw : Proof (n := 5) [] (.imp (.eq (.var 0) (tagTerm 8 (.var 1)))
    (.imp (checkAt (.var 1) (.var 2) (.var 3) (.var 4))
      (checkAt (.var 0) (.var 2) (.var 3) (.var 4)))) := by
  refine .impIntro (.impIntro (.allIntro ?_))
  simp only [List.map,shiftCheck,shiftTag]
  exact .impIntro (negPair (a := rise (.var (n := 5) 1))
    (.logical (.premise (.succ (.succ .zero)))) (.logical (.premise (.succ .zero)))
    (.logical (.premise .zero)))

def exLaw : Proof (n := 5) [] (.imp (.eq (.var 0) (tagTerm 11 (.var 1)))
    (.imp (checkAt (.var 1) (.var 2) (.var 3) (.var 4))
      (checkAt (.var 0) (.var 2) (.var 3) (.var 4)))) := by
  refine .impIntro (.impIntro (.allIntro ?_))
  simp only [List.map,shiftCheck,shiftTag]
  exact .impIntro (bindPair (a := rise (.var (n := 5) 1))
    (.logical (.premise (.succ (.succ .zero)))) (.logical (.premise (.succ .zero)))
    (.logical (.premise .zero)))

def pairLaw : Proof (n := 6) [] (.imp (.eq (.var 0) (joinCode 9 (.var 1) (.var 2)))
    (.imp (checkAt (.var 1) (.var 3) (.var 4) (.var 5))
      (.imp (checkAt (.var 2) (.var 3) (.var 4) (.var 5))
        (checkAt (.var 0) (.var 3) (.var 4) (.var 5))))) := by
  refine .impIntro (.impIntro (.impIntro (.allIntro ?_)))
  simp only [List.map,shiftCheck,shiftPair]
  exact .impIntro (bothPair (a := rise (.var (n := 6) 1)) (b := rise (.var (n := 6) 2))
    (.logical (.premise (.succ (.succ (.succ .zero)))))
    (.logical (.premise (.succ (.succ .zero)))) (.logical (.premise (.succ .zero)))
    (.logical (.premise .zero)))

end Build
end MixedRead
end TimeTravelZF.Arithmetic.Certificate.SourceProgram.Checked