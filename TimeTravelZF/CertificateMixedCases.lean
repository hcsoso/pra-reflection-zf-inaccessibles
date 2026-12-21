
import TimeTravelZF.CertificateMixedLaw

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
open CleanRead.Build (width board leftEnv rightEnv ready args)
open TreeScan.Travel (fst snd pair)
open ClaimCode.Path.ArithmeticRead.Traverse (call callEq five)
open ClaimCode.Path.ArithmeticRead.Logic.Machine.Denied (arity exactWidth)
open ClaimCode.Path.ArithmeticRead.Logic (Atomic.parts Atomic.tagLimit)
open Script.Scan (scopeValue)
open Descent (bump bumpZero bumpNext normalize give take)
open Target (choose)
variable {e s q : Term n}


def fields (e v t : Term n) : Fin 5 → Term n :=
  Fin.cases v (Fin.cases t (Fin.cases (board e) (Fin.cases (leftEnv e) (Fin.cases (rightEnv e) Fin.elim0))))

def fieldsOk (h : Proof Δ (ready e)) (a : Term n) (ht : Proof Δ (expression (width e) t)) :
    ∀ j, Proof Δ (expression (width e) (fields e (value a) t j)) :=
  fun j => Fin.cases (valueOk a _) (Fin.cases ht (Fin.cases h.conjRight.conjLeft
    (Fin.cases h.conjRight.conjRight.conjLeft
      (Fin.cases h.conjRight.conjRight.conjRight (fun k => Fin.elim0 k))))) j

def plainCase (h : Proof Δ (ready e)) (j : Nat) (lo : 5 < j) (hi : j < 8)
    (ht : Proof Δ (expression (width e) t))
    (r : Row Δ (width e) (CleanRead.Build.context e) (normalized j (value a) t)) :
    Row Δ (width e) (CleanRead.Build.context e) (goal e a) := by
  let ctx := h.conjLeft
  let l := Template.Standard.applyFixed (directValid (fieldsOk h a ht)) (fromEnv ctx) (atomLaw j lo hi)
  have eq : Pattern.form (ClaimCode.Path.ArithmeticRead.direct (fields e (value a) t))
      (.eq (.var 0) (tagTerm j (.var 1))) = normalized j (value a) t := by
    have : j = 6 ∨ j = 7 := by omega
    rcases this with rfl | rfl <;> rfl
  rw [← eq] at r
  exact ⟨_,applyRow ctx (goalOk h a) l.check r.check⟩

def negativeCase (h : Proof Δ (ready e)) (q : Proof Δ (inForm i (cons .one a)))
    (r : Row Δ (width e) (CleanRead.Build.context e) (goal e a)) :
    Row Δ (width e) (CleanRead.Build.context e) (goal e (cons .one a)) := by
  let ctx := h.conjLeft
  let u := cons .one a
  let tag := negRow (fromEnv ctx) (needLive q)
  let l := Template.Standard.applyFixed (directValid (fieldsOk h u (valueOk a _))) (fromEnv ctx) negLaw
  have out := goalOk h u
  exact ⟨_,applyRow ctx out (applyRow ctx (arrowOk (goalOk h a) out) l.check tag.check) r.check⟩

def binderCase (h : Proof Δ (ready e)) (q : Proof Δ (inForm i (cons (.numeral 3) a)))
    (r : Row Δ (width e) (CleanRead.Build.context e) (goal e a)) :
    Row Δ (width e) (CleanRead.Build.context e) (goal e (cons (.numeral 3) a)) := by
  let ctx := h.conjLeft
  let u := cons (.numeral 3) a
  let tag := exRow (fromEnv ctx) (needLive q)
  let l := Template.Standard.applyFixed (directValid (fieldsOk h u (valueOk a _))) (fromEnv ctx) exLaw
  have out := goalOk h u
  exact ⟨_,applyRow ctx out (applyRow ctx (arrowOk (goalOk h a) out) l.check tag.check) r.check⟩

def pairCase (h : Proof Δ (ready e)) (q : Proof Δ (inForm i (split (.numeral 2) a b)))
    (l : Row Δ (width e) (CleanRead.Build.context e) (goal e a)) (r : Row Δ (width e) (CleanRead.Build.context e) (goal e b)) :
    Row Δ (width e) (CleanRead.Build.context e) (goal e (split (.numeral 2) a b)) := by
  let ctx := h.conjLeft
  let u := split (.numeral 2) a b
  let tag := andRow (fromEnv ctx) (needLive q)
  let σ : Fin 6 → Term n := Fin.cases (value u) (fields e (value a) (value b))
  have args : ∀ j, Proof Δ (expression (width e) (σ j)) :=
    fun j => Fin.cases (valueOk u _) (fieldsOk h a (valueOk b _)) j
  let law := Template.Standard.applyFixed (directValid args) (fromEnv ctx) pairLaw
  have out := goalOk h u
  have mid := arrowOk (goalOk h b) out
  exact ⟨_,applyRow ctx out (applyRow ctx mid
    (applyRow ctx (arrowOk (goalOk h a) mid) law.check tag.check) l.check) r.check⟩
def equalCase (ctx : Proof Δ (ready e))
    (h : Proof Δ (inForm i (cons .zero (split (.numeral 0) x y)))) :
    Row Δ (width e) (CleanRead.Build.context e) (goal e (cons .zero (split (.numeral 0) x y))) := by
  have q := needLive h
  have both := bothAt (Bounds.sameArity x y) (mask .zero
    (liveEq (Bounds.atomicArity (split (.numeral 0) x y)) q))
  have l := runOk (width e) (quotedOk (unmask both.conjLeft))
  have r := runOk (width e) (quotedOk (unmask both.conjRight))
  exact plainCase ctx 6 (by decide) (by decide) (appTwo .pairCode l r)
    (equalRow (fromEnv ctx.conjLeft) q)

def lessCase (ctx : Proof Δ (ready e))
    (h : Proof Δ (inForm i (cons .zero (split (.numeral 1) x y)))) :
    Row Δ (width e) (CleanRead.Build.context e) (goal e (cons .zero (split (.numeral 1) x y))) := by
  have q := needLive h
  have both := bothAt (Bounds.lessArity x y) (mask .zero
    (liveEq (Bounds.atomicArity (split (.numeral 1) x y)) q))
  have l := runOk (width e) (quotedOk (unmask both.conjLeft))
  have r := runOk (width e) (quotedOk (unmask both.conjRight))
  exact plainCase ctx 7 (by decide) (by decide) (appTwo .pairCode l r)
    (lessRow (fromEnv ctx.conjLeft) q)


end Build
end MixedRead
end TimeTravelZF.Arithmetic.Certificate.SourceProgram.Checked
