import TimeTravelZF.CertificateAdmissionDescendant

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

open Inaccessible.Induction.Provenance (notObject)
open Inaccessible.Induction.Provenance.Frozen (signs otherHead)
open TreeScan.Travel.Inputs.Archive (Links.negShape Links.headShape)
open ClaimCode.Path.ArithmeticRead (direct)
open Pattern (form)

def singleton (v : Term n) : Fin 1 → Term n := Fin.cases v Fin.elim0
def signed (v : Term n) := Pattern.form (fun _ => singleton v) (signs (.var 0))
def goal (a : Term n) := signed (value a)

theorem reduce {m : Nat} (σ : Pattern.Slots n m) (x : Term m) :
    Pattern.form σ (signs x) = signed (Pattern.expr (σ 0) x) := by rfl

def goalOk (w a : Term n) : Proof Δ (well w (goal a)) := by
  have h : ∀ i, Proof Δ (expression w (singleton (value a) i)) :=
    fun i => Fin.cases (valueOk a w) (fun j => Fin.elim0 j) i
  have e := Pattern.formProof (directValid h).valid (signs (.var 0))
  rw [reduce] at e
  exact e

def law (j : Nat) (ne : j ≠ 10) (other : j ≠ 8) :
    Proof (n := 2) [] (.imp (.eq (.var 0) (tagTerm j (.var 1))) (signs (.var 0))) :=
  .impIntro (.conjIntro (notObject ne (.logical (.premise .zero)))
    (otherHead other (.logical (.premise .zero))))

def negLaw : Proof (n := 2) [] (.imp (.eq (.var 0) (tagTerm 8 (.var 1)))
    (.imp (signs (.var 1)) (signs (.var 0)))) := by
  let A := Formula.eq (.var (n := 2) 0) (tagTerm 8 (.var 1))
  let B := signs (.var (n := 2) 1)
  have e : Proof [B,A] A := .logical (.premise (.succ .zero))
  have v : Proof [B,A] B := .logical (.premise .zero)
  have child := (mapOne .rightCode (mapOne .pred (mapOne _ e))).eqTrans
    (TreeScan.Travel.Inputs.Archive.Links.negShape (.var 1))
  have tag := (mapOne .leftCode (mapOne .pred child)).eqTrans
    (TreeScan.Travel.Inputs.Archive.Links.headShape (.var 1))
  exact .impIntro (.impIntro (.conjIntro (notObject (by decide : 8 ≠ 10) e)
    (.impIntro (.impIntro (.impElim (PRA.under _ (PRA.under _ v.conjLeft))
      ((PRA.under _ (PRA.under _ tag.symmEq)).eqTrans (.logical (.premise .zero))))))))

def plainCase (ctx : Proof Δ (envOk w g)) (j : Nat) (hj : j = 6 ∨ j = 7 ∨ j = 9 ∨ j = 11)
    (hx : Proof Δ (expression w x)) (r : Row Δ w g (normalized j (value a) x)) :
    Row Δ w g (goal a) := by
  have args : ∀ z, Proof Δ (expression w (slots (value a) x z)) :=
    fun z => Fin.cases (valueOk a w) (Fin.cases hx (fun k => Fin.elim0 k)) z
  let l := Template.Standard.applyFixed (directValid args) (fromEnv ctx) (law j (by omega) (by omega))
  have e : Pattern.form (direct (slots (value a) x)) (.eq (.var 0) (tagTerm j (.var 1))) =
      normalized j (value a) x := by
    rcases hj with rfl | rfl | rfl | rfl <;> rfl
  have z := r
  rw [← e] at z
  exact ⟨_,applyRow ctx (goalOk _ _) l.check z.check⟩

def negativeCase (ctx : Proof Δ (envOk w g)) (h : Proof Δ (inForm i (cons .one a)))
    (r : Row Δ w g (goal a)) : Row Δ w g (goal (cons .one a)) := by
  let u := cons .one a
  let tag := negRow (fromEnv ctx) (needLive h)
  have args : ∀ j, Proof Δ (expression w (slots (value u) (value a) j)) :=
    fun j => Fin.cases (valueOk u w) (Fin.cases (valueOk a w) (fun k => Fin.elim0 k)) j
  let l := Template.Standard.applyFixed (directValid args) (fromEnv ctx) negLaw
  have out := goalOk (Δ := Δ) w u
  have mid := arrowOk (goalOk w a) out
  exact ⟨_,applyRow ctx out (applyRow ctx mid l.check tag.check) r.check⟩

end SignRead
end TimeTravelZF.Arithmetic.Certificate.SourceProgram.Checked
