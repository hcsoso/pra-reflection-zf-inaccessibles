import TimeTravelZF.CertificateAllowanceRead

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


namespace AllowanceRead
open Template (Row Ambient pairMove)
open Walk (Action)
open AnswerCode.Route.Service (numeralStep)
open Inaccessible.Deduction.Permanent.Merge.Reserve.History (numberSubst)
variable {g p t : Term n}

open ClaimCode.Path (fromEnv)
open ClaimCode.Path.ArithmeticRead (directValid)
open ClaimCode.Matching (headArgs)

def stepLaw : Proof (n := 3) [] (.imp (.eq (.var 0) (.unary .succ (.var 1)))
    (.imp (.eq (.var 1) (.var 2)) (.eq (.var 0) (.unary .succ (.var 2))))) := by
  refine .impIntro (.impIntro ?_)
  exact Proof.eqTrans (.logical (.premise (.succ .zero))) (mapOne .succ (.logical (.premise .zero)))

def start (ctx : Proof Δ (envOk w g)) (ht : Proof Δ (expression w t)) :
    Row Δ w g (goal .zero t) := by
  have h := equationRow ctx (sourceOk .zero ht) (Assembly.literalOk w) (sourceZero t)
  have e : Proof Δ (.eq (target .zero) zeroCode) := iterBase _ _
  exact Row.cast ⟨_,h⟩ (pairMove 1 (.refl _) e.symmEq)

def advance (ctx : Proof Δ (envOk w g)) (ht : Proof Δ (expression w t))
    (r : Row Δ w g (goal i t)) : Row Δ w g (goal (.unary .succ i) t) := by
  have a := sourceOk (.unary .succ i) ht
  have b := sourceOk i ht
  have c := numeralOk (Δ := Δ) w i
  have args : ∀ j, Proof Δ (expression w (headArgs (source (.unary .succ i) t)
      (source i t) (target i) j)) :=
    fun j => Fin.cases a (Fin.cases b (Fin.cases c (fun k => Fin.elim0 k))) j
  let l := Template.Standard.applyFixed (directValid args) (fromEnv ctx) stepLaw
  have e := equationRow ctx a (appOne .succ b) (sourceNext i t)
  have out := equalsOk a (appOne .succ c)
  have mid := arrowOk (equalsOk b c) out
  exact Row.cast ⟨_,applyRow ctx out (applyRow ctx mid l.check e) r.check⟩
    (pairMove 1 (.refl _) (numeralStep i).symmEq)

def ready (w g t : Term n) := Formula.conj (envOk w g) (expression w t)
def stepInput (i p w g t : Term n) :=
  Formula.conj (ready w g t) (Assembly.checked p w g (goal i t))

def baseTemplate :
    Row [ready (.var 0) (.var 1) (.var (n := 3) 2)] (.var 0) (.var 1) (goal .zero (.var 2)) := by
  let A := ready (.var 0) (.var 1) (.var (n := 3) 2)
  have h : Proof [A] A := .logical (.premise .zero)
  exact start h.conjLeft h.conjRight

def stepTemplate :
    Row [stepInput (.var 0) (.var 1) (.var 2) (.var 3) (.var (n := 5) 4)]
      (.var 2) (.var 3) (goal (.unary .succ (.var 0)) (.var 4)) := by
  let A := stepInput (.var 0) (.var 1) (.var 2) (.var 3) (.var (n := 5) 4)
  have h : Proof [A] A := .logical (.premise .zero)
  exact advance h.conjLeft.conjLeft h.conjLeft.conjRight ⟨_,h.conjRight⟩

end AllowanceRead
end TimeTravelZF.Arithmetic.Certificate.SourceProgram.Checked
