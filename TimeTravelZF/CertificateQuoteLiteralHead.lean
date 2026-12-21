import TimeTravelZF.CertificateQuoteZero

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


namespace Literal
open Template (Row Ambient pairMove)
open Walk (Action)
open AnswerCode.Route.Service (numeralStep)
open Inaccessible.Deduction.Permanent.Merge.Reserve.History (numberSubst)
variable {g p t : Term n}

def source (i : Term n) := run (.unary literal i)
def target (i : Term n) := Term.unary Target.numerals i
def goal (i : Term n) := equals (source i) (target i)
def pattern (i : Term n) :=
  equals (source (.unary .succ i)) (successorCode (Walk.var 0))
def unfolded (i : Term n) := equals (source (.unary .succ i)) (successorCode (source i))

def sourceOk (w i : Term n) : Proof Δ (expression w (source i)) :=
  runOk _ (Checked.literalOk i)

def initial (w g : Term n) := row w g (equals (source .zero) zeroCode) 8 .zero
def initialOk (ctx : Proof Δ (envOk w g)) : Proof Δ (Assembly.checked (initial w g) w g (goal .zero)) := by
  have e : Proof Δ (.eq (source .zero) (run (.numeral (program (.zero 2))))) :=
    runMove (iterBase _ _)
  have read := (mapTwo Base.Equations.result e (.refl .zero)).eqTrans (Template.Unfold.zero 2 args0)
  have base := equationRow ctx (sourceOk w .zero) (Assembly.literalOk w) read
  have endEq : Proof Δ (.eq (target .zero) zeroCode) := iterBase _ _
  exact base.eqTrans (mapTwo .nodeCode (.refl _) (mapTwo .nodeCode (.refl _)
    (pairMove 1 (.refl _) endEq.symmEq)))

def sourceNext (i : Term n) :
    Proof Δ (.eq (.binary Base.Equations.result (source (.unary .succ i)) (.numeral 2))
      (successorCode (source i))) := by
  let u := Fuel.unary (program .succ) (.unary literal i)
  have fn := Template.Unfold.symbol (Δ := Δ) (.numeral 2) u args0 2
  have e := MP.right fn
  have r := MP.right e
  have terms := (Template.Unfold.grow (Δ := Δ) (.numeral 2) args0 (.unary literal i) .zero).eqTrans
    (mapTwo .nodeCode (.refl _) (Template.Unfold.empty _ _))
  have mapped := (binaryComp Base.Equations.rows _ _ _ (MP.right r)
    (pairAt (Template.Unfold.arity _ u args0 2) (Template.Unfold.vector _ u args0 2))).eqTrans terms
  have out := Template.Unfold.applyRead (MP.left e) (MP.left r) mapped
  refine (mapTwo Base.Equations.result (runMove (Checked.next i)) (.refl _)).eqTrans ?_
  exact Template.Unfold.finish (j := 2) (Template.Unfold.skip (by decide : 0 < 2)
    (Template.Unfold.skip (by decide : 1 < 2) (Template.Unfold.hit (MP.left fn) out)))

def instantiate (i t : Term n) :
    Proof Δ (.eq (instanceOf (pattern i) t)
      (equals (source (.unary .succ i)) (successorCode t))) := by
  let r := Action.inst t
  have l := (runGround (Checked.literalOk (Δ := Δ) (.unary .succ i))).fixed r .zero
  have v : Proof Δ (.eq (r.term .zero (Walk.var 0)) t) :=
    (Walk.substVar 0 0 t).eqTrans (Walk.raisedZero _)
  have u := Template.Root.app r .one (.numeral (program .succ))
    ((r.link _ _ _).eqTrans (mapTwo .nodeCode v (r.empty _)))
  exact (Action.instanceEq _ _).eqTrans ((r.atom _ _ _).eqTrans (pairMove 1 l u))

end Literal

end TimeTravelZF.Arithmetic.Certificate.SourceProgram.Checked