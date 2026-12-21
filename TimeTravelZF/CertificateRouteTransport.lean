import TimeTravelZF.CertificateRouteStep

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



def negMove (h : Proof Δ (.eq a b)) :
    Proof Δ (.eq (Assembly.neg a) (Assembly.neg b)) :=
  pairMove 3 h (.refl bottom)

def addressMove (trial : Bool) (t : Term n) (h : Proof Δ (.eq a b)) :
    Proof Δ (.eq (atAddress trial t a) (atAddress trial t b)) := by
  cases trial
  · exact mapTwo Substitution.instantiate h (.refl t)
  · exact mapTwo Substitution.instantiate (mapTwo Shift.form h (.refl .one)) (.refl t)

def rowMove (code : Proof Δ (.eq p r)) (form : Proof Δ (.eq a b))
    (row : Proof Δ ((rules L).ok r w g (Assembly.neg a))) :
    Proof Δ ((rules L).ok p w g (Assembly.neg b)) :=
  (mapOne (course (Scan.step (rules L).scanner)) code).eqTrans
    (row.eqTrans (mapTwo .nodeCode (.refl w) (mapTwo .nodeCode (.refl g) (negMove form))))

def itemMove (x e : Term n) (h : Proof Δ (.eq a b)) :
    Proof Δ (.eq (P.item x a e) (P.item x b e)) :=
  addressMove P.trial (P.T e) (pairMove 2
    (pairMove 1 (.refl _) (mapOne Target.numerals (mapOne .pred (mapOne tailP h)))) (.refl _))

def validMove (h : Proof Δ (.eq a b)) (v : Proof Δ (P.valid x a e)) :
    Proof Δ (P.valid x b e) :=
  rowMove (mapThree P.branch (.refl x) (mapOne .pred (mapOne tailP h.symmEq)) (.refl e))
    (P.itemMove x e h) v

def assembled (x e : Term n) :=
  (rules P.language).ok (P.output x e) (P.W e) (P.G e) (Assembly.neg (P.goal x e))

def empty (ctx : Proof Δ (envOk (P.W e) (P.G e))) :
    Proof Δ (P.assembled .zero e) :=
  rowMove (P.outputNil e) (emptyEq P.trial P.claim (P.T e) (P.seed e)).symmEq
    (stopOk P.language ctx)

def extend (safe : Safe P.claim)
    (ctx : Proof Δ (envOk (P.W e) (P.G e))) (arg : Proof Δ (expression (P.W e) (P.T e)))
    (h : Proof Δ (.eq (P.current y e) (P.cursor y e)))
    (branch : Proof Δ (P.valid x (P.current y e) e))
    (tail : Proof Δ (P.assembled y e)) :
    Proof Δ (P.assembled (cons x y) e) := by
  have left := atAddressOk P.trial arg (clauseOk safe _ x (P.current y e))
  have right := atAddressOk P.trial arg
    (Translation.moveWell (mapOne headP h) (allRows safe _ y (P.seed e)))
  have addr := addressMove P.trial (P.T e) (mapOne headP h)
  have old := rowMove (.refl _) addr.symmEq tail
  have both := mergeOk ctx left right branch old
  have lineEq := pairMove 3 (negMove (P.itemMove x e h)) addr
  exact rowMove (P.outputStep x y e) (lineEq.eqTrans
    (splitEq P.trial P.claim (P.T e) x y (P.seed e)).symmEq) both

end Plan

end Route
end TimeTravelZF.Arithmetic.Certificate.AnswerCode