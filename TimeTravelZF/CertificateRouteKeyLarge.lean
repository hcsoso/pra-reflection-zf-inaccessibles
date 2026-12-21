import TimeTravelZF.CertificateRouteKeyAction

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.AnswerCode
open Program Stopping Coding PRLogic PRA Scan Assembly
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open Template (Row HistoryRow pairMove)
open Walk (Action)
variable {n : Nat} {Δ : List (Formula n)} {w g a b t x y p : Term n}
variable {L : HistoryInduction.Language} {f : Program 1}
set_option maxHeartbeats 2000000

namespace Route

open TreeScan.Travel.Inputs (Test.termEq)
open Inaccessible.Deduction.Permanent.Merge.Reserve.History (numberSubst)
open TreeScan.Travel.Inputs.Test (correct)
variable {s e u r : Term n}

namespace Service
open Maximal (existsCode)
open Template (Ambient)
open TreeScan.Travel.Agreement hiding project
open Indexed (X W fetch scan)
open Lifting (ensure open2 open5 ltL ltR)
variable {d k : Term n} {trial : Bool}

open Template.Standard (Fits Admissible)
open Pattern (Slots index)
open Walk (shiftVar substVar raised)
open Parameter (Slot Procedure ArithmeticRow InductionRow)




open Walk (var raisedNext raisedZero)


open Compiler.Layout (localInputs)
open Inaccessible.Induction

def keyTail := Term.binary .add (.numeral 8) (.unary .succ (Compiler.origin key))

def keyLarge : Proof localInputs (.eq key (.unary .succ (.unary .succ keyTail))) := by
  let t := Term.unary .succ (Compiler.origin key)
  exact localKey.eqTrans ((succAdd (.numeral 9) t).eqTrans (mapOne .succ (succAdd (.numeral 8) t)))

def keyForm : Formula 2 := .eq (Provenance.key (.var 0)) (.unary .succ (.unary .succ (.var 1)))

def keyValues (z : Nat → Term 2) : Slots 2 2 := fun d =>
  Fin.cases (z (2+d)) (fun _ => .unary Target.numerals keyTail)

def exprMove (h : Proof Δ (.eq a b)) (x : Term 1) :
    Proof Δ (.eq (Pattern.expr (fun _ => a) x) (Pattern.expr (fun _ => b) x)) := by
  match x with
  | .var _ => exact h
  | .app u v =>
    exact mapTwo .nodeCode (.refl _) (mapTwo .nodeCode (.refl _)
      (mapTwo .nodeCode (.refl _) (Slot.argsEq (fun i => exprMove h (v i)))))

def keyMove (h : Proof Δ (.eq a b)) : Proof Δ (.eq (readKey a) (readKey b)) :=
  exprMove h (Provenance.key (.var 0))

def keyRead {a₂ : Term 2} {z : Nat → Term 2} (h : Proof localInputs (.eq a₂ (z 2))) :
    Proof localInputs (.eq (keyLine a₂ key) (Pattern.form (keyValues z) keyForm)) := by
  let u := Term.unary .succ keyTail
  have one := numeralStep (Δ := localInputs) keyTail
  have two := (mapOne Target.numerals keyLarge).eqTrans (numeralStep u)
  exact pairMove 1 (keyMove h) (two.eqTrans
    (mapTwo .nodeCode (.refl _) (mapTwo .nodeCode (.refl _)
      (mapTwo .nodeCode (.refl _) (mapTwo .nodeCode one (.refl _))))))

namespace Site
variable {B : Compiler.Layout} {S : Site B} {s : Slot 2}

def Address.keyValid (a : S.Address s) :
    Admissible localInputs (keyValues a.value) (layer B) := by
  constructor
  · intro d i
    refine Fin.cases ?_ (fun _ => ?_) i
    · exact a.valid.valid d 0
    · exact numeralOk _ _
  · constructor
    · intro d j le i
      refine Fin.cases ?_ (fun _ => ?_) i
      · exact a.valid.stable.shift d j le 0
      · exact fixedNumeral .shift _ _
    · intro d j le i t
      refine Fin.cases ?_ (fun _ => ?_) i
      · exact a.valid.stable.subst d j le 0 t
      · exact fixedNumeral (.inst t) _ _

def Address.largeKey (a : S.Address s) (cap : Slot.formulaPeak keyForm < s.arity) :
    S.fact (s.form (keyValues a.value) keyForm) := by
  have e := keyDouble (Δ := localInputs) B.trial (T B) key
  exact S.selected.cast (e.eqTrans ((keyRead (z := a.value) (a.agrees 2)).eqTrans
    (s.staticForm _ _ cap)))

end Site
end Service
end Route
end TimeTravelZF.Arithmetic.Certificate.AnswerCode