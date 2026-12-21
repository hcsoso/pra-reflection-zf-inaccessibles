import TimeTravelZF.CertificateRouteEquations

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

namespace Plan
variable (P : Plan)



def current (x e : Term n) := head (P.run x e)
def pending (x e : Term n) := atAddress P.trial (P.T e) (rest (P.current x e))

def cursorNil (e : Term n) :
    Proof Δ (.eq (P.current .zero e) (P.cursor .zero e)) :=
  (mapOne tailP (P.runNil e)).eqTrans (readCursor _ _ _)

def outputNil (e : Term n) :
    Proof Δ (.eq (P.output .zero e) (stopCode (P.W e) (P.G e))) :=
  (mapOne tailP (mapOne headP (P.runNil e))).eqTrans (readProof _ _ _)

def acceptNil (e : Term n) : Proof Δ (P.accepts .zero e) :=
  (mapOne headP (mapOne headP (P.runNil e))).eqTrans (readFlag _ _ _)

def cursorStep (x : Term n) (h : Proof Δ (.eq (P.current y e) (P.cursor y e))) :
    Proof Δ (.eq (P.current (cons x y) e) (P.cursor (cons x y) e)) := by
  have v := foldCons (Δ := Δ) nilP (cell keyCode P.claim) x y (P.seed e)
  exact (mapOne tailP (P.runCons x y e)).eqTrans ((readCursor _ _ _).eqTrans
    ((mapThree (cell keyCode P.claim) (.refl x) h (.refl _)).eqTrans v.symmEq))

def outputStep (x y e : Term n) :
    Proof Δ (.eq (P.output (cons x y) e)
      (merge (P.W e) (P.G e) (P.item x (P.current y e) e) (P.pending y e)
        (P.branchCode x (P.current y e) e) (P.output y e))) :=
  (mapOne tailP (mapOne headP (P.runCons x y e))).eqTrans (readProof _ _ _)

def verdictStep (x y e : Term n) :
    Proof Δ (.eq (flagAt (P.run (cons x y) e)) (P.verdict x (P.run y e) e)) :=
  (mapOne headP (mapOne headP (P.runCons x y e))).eqTrans (readFlag _ _ _)

def takeStep (h : Proof Δ (P.accepts (cons x y) e)) :
    Proof Δ (P.accept x (P.run y e) e) :=
  (P.reflect x (P.run y e) e).take ((P.verdictStep x y e).symmEq.eqTrans h)

def giveStep (h : Proof Δ (P.accept x (P.run y e) e)) :
    Proof Δ (P.accepts (cons x y) e) :=
  (P.verdictStep x y e).eqTrans ((P.reflect x (P.run y e) e).give h)

end Plan

end Route
end TimeTravelZF.Arithmetic.Certificate.AnswerCode