import TimeTravelZF.CertificateRouteApply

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


def insidePair (ok : Proof Δ (well w (Assembly.conj x y))) :
    Proof Δ (.conj (well w x) (well w y)) := by
  let i : Term n := .numeral 2
  let z := cons i (cons x y)
  let xs := env Sentence.step z w
  have p := MP.right (sourceAt (Δ := Δ) Sentence.step z w)
  have q := depthAt (Δ := Δ) Sentence.step z w
  have h := (ensure p (open2 ok)).conjRight
  have l := prior (MP.left p) q (WidthScan.less w (ltL i x y))
  have r := prior (MP.right p) q (WidthScan.less w (ltR i x y))
  have e := gateElim l (constantAt 1 xs) h
  have f := (gateElim r (constantAt 1 xs) e.conjRight).conjLeft
  exact .conjIntro e.conjLeft f

def insideExists (ok : Proof Δ (well w (existsCode x))) :
    Proof Δ (well (.unary .succ w) x) := by
  let z := cons (.numeral 5) x
  have q := depthAt (Δ := Δ) Sentence.step z w
  have e := prior (MP.right (sourceAt Sentence.step z w))
    (unaryComp .succ _ (env Sentence.step z w) q) (WidthScan.deeper w (rightBound _ _))
  exact e.symmEq.eqTrans (open5 ok)

def shifted (trial : Bool) (d a : Term n) :=
  if trial then Action.form .shift (.unary .succ d) a else a

def opened (trial : Bool) (t d a : Term n) :=
  Action.form (.inst t) d (shifted trial d a)

def shiftedExists (trial : Bool) (d a : Term n) :
    Proof Δ (.eq (shifted trial d (existsCode a))
      (existsCode (shifted trial (.unary .succ d) a))) := by
  cases trial
  · exact .refl _
  · exact Action.binder .shift 4 (by decide) _ _

def shiftedPair (trial : Bool) (d a b : Term n) :
    Proof Δ (.eq (shifted trial d (Assembly.conj a b))
      (Assembly.conj (shifted trial d a) (shifted trial d b))) := by
  cases trial
  · exact .refl _
  · exact Action.connective .shift 1 (by decide) (by decide) _ _ _

def openMove (t d : Term n) (h : Proof Δ (.eq a b)) :
    Proof Δ (.eq (Action.form (.inst t) d a) (Action.form (.inst t) d b)) :=
  mapThree (Substitution.scanWith Substitution.formulaStep) h (.refl _) (.refl _)

def openExists (trial : Bool) (t d a : Term n) :
    Proof Δ (.eq (opened trial t d (existsCode a))
      (existsCode (opened trial t (.unary .succ d) a))) :=
  (openMove t d (shiftedExists trial d a)).eqTrans (Action.binder (.inst t) 4 (by decide) _ _)

def openPair (trial : Bool) (t d a b : Term n) :
    Proof Δ (.eq (opened trial t d (Assembly.conj a b))
      (Assembly.conj (opened trial t d a) (opened trial t d b))) :=
  (openMove t d (shiftedPair trial d a b)).eqTrans
    (Action.connective (.inst t) 1 (by decide) (by decide) _ _ _)

def openAddress (trial : Bool) (t a : Term n) :
    Proof Δ (.eq (atAddress trial t a) (opened trial t .zero a)) := by
  cases trial <;> exact Action.instanceEq _ _

end Service
end Route
end TimeTravelZF.Arithmetic.Certificate.AnswerCode