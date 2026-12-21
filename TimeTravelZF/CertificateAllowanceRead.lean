import TimeTravelZF.CertificateRouteCostFunding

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

def input (t : Term n) := cons t .zero
def call (f t : Term n) := appCode .one f (input t)
def source (i t : Term n) := call (.unary Fuel.numbers i) t
def target (i : Term n) := Term.unary Target.numerals i
def goal (i t : Term n) := equals (source i t) (target i)

def move (e : Proof Δ (.eq a b)) (t : Term n) : Proof Δ (.eq (call a t) (call b t)) :=
  mapTwo .nodeCode (.refl _) (mapTwo .nodeCode (.refl _) (mapTwo .nodeCode e (.refl _)))

def sourceOk (i : Term n) (ht : Proof Δ (expression w t)) :
    Proof Δ (expression w (source i t)) :=
  applicationOk (Fuel.numbersOk i) (consArgs ht (nilArgs w))

def zeroSymbol :
    Proof Δ (.eq (.unary Fuel.numbers .zero)
      (Fuel.compose .zero (.numeral (program (.zero 0))) .zero)) := by
  let f := program (.zero 0)
  have u := nodeNumeral (Δ := Δ) f 0
  have v := (nodeNumeral (Δ := Δ) 0 (Coding.node f 0)).eqTrans (mapTwo .nodeCode (.refl _) u)
  exact (iterBase Fuel.base Fuel.step).eqTrans ((nodeNumeral 3 _).eqTrans
    (mapTwo .nodeCode (.refl _) v))

def sourceZero (t : Term n) :
    Proof Δ (.eq (.binary Base.Equations.result (source .zero t) (.numeral 2)) zeroCode) := by
  let u := Fuel.compose (n := n) .zero (.numeral (program (.zero 0))) .zero
  have fn := Template.Unfold.symbol (Δ := Δ) .one u (input t) 2
  have e := MP.right fn
  have r := MP.right e
  have mapped := (binaryComp Base.Equations.rows _ _ _ (MP.right r)
    (pairAt (Template.Unfold.arity _ u (input t) 2) (Template.Unfold.vector _ u (input t) 2))).eqTrans
      (Template.Unfold.empty _ _)
  have out := Template.Unfold.applyRead (MP.left e) (MP.left r) mapped
  refine (mapTwo Base.Equations.result (move zeroSymbol t) (.refl _)).eqTrans ?_
  refine (Template.Unfold.finish (j := 2) (Template.Unfold.skip (by decide : 0 < 2)
    (Template.Unfold.skip (by decide : 1 < 2) (Template.Unfold.hit (MP.left fn) out)))).eqTrans ?_
  exact Template.Standard.zero Template.Standard.noSlots

def sourceNext (i t : Term n) :
    Proof Δ (.eq (.binary Base.Equations.result (source (.unary .succ i) t) (.numeral 2))
      (successorCode (source i t))) := by
  let u := Fuel.unary (program .succ) (.unary Fuel.numbers i)
  have fn := Template.Unfold.symbol (Δ := Δ) .one u (input t) 2
  have e := MP.right fn
  have r := MP.right e
  have terms := (Template.Unfold.grow (Δ := Δ) .one (input t) (.unary Fuel.numbers i) .zero).eqTrans
    (mapTwo .nodeCode (.refl _) (Template.Unfold.empty _ _))
  have mapped := (binaryComp Base.Equations.rows _ _ _ (MP.right r)
    (pairAt (Template.Unfold.arity _ u (input t) 2) (Template.Unfold.vector _ u (input t) 2))).eqTrans terms
  have out := Template.Unfold.applyRead (MP.left e) (MP.left r) mapped
  refine (mapTwo Base.Equations.result (move (Fuel.next i) t) (.refl _)).eqTrans ?_
  exact Template.Unfold.finish (j := 2) (Template.Unfold.skip (by decide : 0 < 2)
    (Template.Unfold.skip (by decide : 1 < 2) (Template.Unfold.hit (MP.left fn) out)))


end AllowanceRead
end TimeTravelZF.Arithmetic.Certificate.SourceProgram.Checked
