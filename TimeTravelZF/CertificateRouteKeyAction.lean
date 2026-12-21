import TimeTravelZF.CertificateRouteNumerals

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

def readKey (z : Term n) :=
  Pattern.expr (fun _ : Fin 1 => z) (Inaccessible.Induction.Provenance.key (.var 0))

def keyLine (z i : Term n) := equals (readKey z) (.unary Target.numerals i)

def lineAt (i : Term n) :
    Proof Δ (.eq (equals (.numeral keyCode) (.unary Target.numerals i)) (keyLine (var 0) i)) := by
  have h := exprEq (n := n) (Δ := Δ) (Inaccessible.Induction.Provenance.key (.var (n := 1) 0))
  have e : (fun j : Fin 1 => cons (.zero (n := n)) (.numeral j.val)) = (fun _ => var 0) := by
    funext j
    exact Fin.cases rfl (fun i => Fin.elim0 i) j
  rw [e] at h
  exact pairMove 1 h (.refl _)

def keyAction (r : Action n) (d i : Term n) (h : Proof Δ (.eq (r.term d a) b)) :
    Proof Δ (.eq (r.form d (keyLine a i)) (keyLine b i)) := by
  have e : Proof Δ (.eq (r.term d (readKey a)) (readKey b)) :=
    Template.Standard.copyExpr r d _ _ (fun _ => h) _
  exact (r.atom d _ _).eqTrans (pairMove 1 e (fixedNumeral r d i))

def keyAddress (trial : Bool) (t i : Term n) :
    Proof Δ (.eq (atAddress trial t (equals (.numeral keyCode) (.unary Target.numerals i)))
      (keyLine (raised 0 t) i)) := by
  have p : Proof Δ (.eq (prepare trial (keyLine (var 0) i)) (keyLine (var 0) i)) := by
    cases trial
    · exact .refl _
    · exact keyAction .shift .one i (shiftVar 0 1)
  have e := (Plan.addressMove trial t (lineAt (Δ := Δ) i)).eqTrans
    (mapTwo Substitution.instantiate p (.refl _))
  exact e.eqTrans ((Action.instanceEq _ _).eqTrans
    (keyAction (.inst t) .zero i (substVar 0 0 t)))

def raiseKey (t i : Term n) (j : Nat) :
    Proof Δ (.eq (raisedGoal (keyLine (raised j t) i)) (keyLine (raised (j+1) t) i)) :=
  keyAction .shift .zero i (raisedNext j t).symmEq

def keyDouble (trial : Bool) (t i : Term n) :
    Proof Δ (.eq (double (atAddress trial t (equals (.numeral keyCode) (.unary Target.numerals i))))
      (keyLine (raised 2 t) i)) := by
  have p := (mapTwo Shift.form (keyAddress (Δ := Δ) trial t i) (.refl .zero)).eqTrans (raiseKey t i 0)
  exact (mapTwo Shift.form p (.refl .zero)).eqTrans (raiseKey t i 1)

end Service
end Route
end TimeTravelZF.Arithmetic.Certificate.AnswerCode