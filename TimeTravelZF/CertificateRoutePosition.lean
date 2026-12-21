import TimeTravelZF.CertificateRouteCount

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



variable {i : Term n}

def atIndex (x i e : Term n) :=
  atAddress P.trial (P.T e) (Assembly.conj
    (equals (.numeral keyCode) (.unary Target.numerals i)) (selected P.claim x))

def obligation (x i e : Term n) :=
  (rules P.language).ok (.ternary P.branch x i e) (P.W e) (P.G e)
    (Assembly.neg (P.atIndex x i e))

def locate (x e : Term n) (h : Proof Δ (.eq (index u) i)) :
    Proof Δ (.eq (P.item x u e) (P.atIndex x i e)) :=
  addressMove _ _ (pairMove 2 (pairMove 1 (.refl _) (mapOne Target.numerals h)) (.refl _))

def insert (safe : Safe P.claim) (start : Proof Δ (P.starts (cons x y) i e))
    (branch : Proof Δ (P.obligation x i e)) (tail : Proof Δ (P.accepts y e)) :
    Proof Δ (P.accepts (cons x y) e) := by
  have h := P.position start
  exact P.prependChecked safe (rowMove (mapThree P.branch (.refl x) h (.refl e))
    (P.locate x e h).symmEq branch) tail

def recover (safe : Safe P.claim) (start : Proof Δ (P.starts (cons x y) i e))
    (ok : Proof Δ (P.accepts (cons x y) e)) : Proof Δ (P.obligation x i e) := by
  have h := P.position start
  exact rowMove (mapThree P.branch (.refl x) h.symmEq (.refl e)) (P.locate x e h)
    (P.inspectChecked safe ok).conjRight

def bothSigns (a y : Term n) := cons (cons .one a) (cons (cons .zero a) y)

def insertBoth (safe : Safe P.claim) (start : Proof Δ (P.starts (bothSigns a y) i e))
    (pos : Proof Δ (P.obligation (cons .one a) i e))
    (neg : Proof Δ (P.obligation (cons .zero a) (.unary .succ i) e))
    (tail : Proof Δ (P.accepts y e)) : Proof Δ (P.accepts (bothSigns a y) e) :=
  P.insert safe start pos (P.insert safe (P.advance start) neg tail)

def signedBody (i b e : Term n) :=
  atAddress P.trial (P.T e) (Assembly.conj
    (equals (.numeral keyCode) (.unary Target.numerals i)) b)

def positive (a i e : Term n) :
    Proof Δ (.eq (P.atIndex (cons .one a) i e) (P.signedBody i bottom e)) :=
  addressMove _ _ (pairMove 2 (.refl _) ((mapThree .ifZero (pairFields.tailNode .one a)
    (.refl _) (.refl bottom)).eqTrans (succBranch _ _ _)))

def negative (a i e : Term n) :
    Proof Δ (.eq (P.atIndex (cons .zero a) i e) (P.signedBody i (.unary P.claim a) e)) :=
  addressMove _ _ (pairMove 2 (.refl _) ((mapThree .ifZero (pairFields.tailNode .zero a)
    (mapOne P.claim (pairFields.headNode .zero a)) (.refl bottom)).eqTrans (zeroBranch _ _)))

end Plan

end Route
end TimeTravelZF.Arithmetic.Certificate.AnswerCode