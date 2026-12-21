import TimeTravelZF.CertificateRouteDiscard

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

/-- The caller supplies only the negative entry program. It receives
the source formula code, the exact occurrence index and the common parameter. -/
def routeSign := tailP.apply₁ (.proj 0 : Program 3)
def routeBody := headP.apply₁ (.proj 0 : Program 3)
def actual := P.branch.apply₃ routeBody (.proj 1) (.proj 2)
def signed : Plan := { P with branch := ifZero.apply₃ routeSign P.actual P.skipProgram }

def skipRoute (a i e : Term n) :
    Proof Δ (.eq (.ternary P.signed.branch (cons .one a) i e) (P.skipCode i e)) := by
  let x := cons .one a
  let σ : Fin 3 → Term n := Fin.cases x (Fin.cases i (Fin.cases e Fin.elim0))
  have v : Proof Δ (.eq (.app (.proj 0) σ) x) := .equation (.proj 0 σ)
  exact takeSucc routeSign P.actual P.skipProgram σ
    ((unaryComp tailP _ σ v).eqTrans (pairFields.tailNode .one a)) (P.skipEq x i e)

def actualRoute (a i e : Term n) :
    Proof Δ (.eq (.ternary P.signed.branch (cons .zero a) i e) (.ternary P.branch a i e)) := by
  let x := cons .zero a
  let σ : Fin 3 → Term n := Fin.cases x (Fin.cases i (Fin.cases e Fin.elim0))
  have v : Proof Δ (.eq (.app (.proj 0) σ) x) := .equation (.proj 0 σ)
  have j : Proof Δ (.eq (.app (.proj 1) σ) i) := .equation (.proj 1 σ)
  have k : Proof Δ (.eq (.app (.proj 2) σ) e) := .equation (.proj 2 σ)
  exact takeZero routeSign P.actual P.skipProgram σ
    ((unaryComp tailP _ σ v).eqTrans (pairFields.tailNode .zero a))
    (ternaryComp P.branch _ _ _ σ ((unaryComp headP _ σ v).eqTrans
      (pairFields.headNode .zero a)) j k)

def required (a i e : Term n) := Assembly.conj (P.keyAt i e)
  (atAddress P.trial (P.T e) (.unary P.claim a))

def service (a i e : Term n) :=
  (rules P.language).ok (.ternary P.branch a i e) (P.W e) (P.G e) (Assembly.neg (P.required a i e))

def skipChecked (ctx : Proof Δ (envOk (P.W e) (P.G e)))
    (arg : Proof Δ (expression (P.W e) (P.T e))) (a i : Term n) :
    Proof Δ (P.signed.obligation (cons .one a) i e) :=
  rowMove (P.skipRoute a i e) (P.positiveEq a i e).symmEq
    (discardOk P.language ctx (P.keyWell arg i))

def actualChecked (h : Proof Δ (P.service a i e)) :
    Proof Δ (P.signed.obligation (cons .zero a) i e) :=
  rowMove (P.actualRoute a i e) (P.negativeEq a i e).symmEq h

def routePair (safe : Safe P.claim) (ctx : Proof Δ (envOk (P.W e) (P.G e)))
    (arg : Proof Δ (expression (P.W e) (P.T e)))
    (start : Proof Δ (P.starts (bothSigns a y) i e))
    (body : Proof Δ (P.service a (.unary .succ i) e))
    (tail : Proof Δ (P.signed.accepts y e)) :
    Proof Δ (P.signed.accepts (bothSigns a y) e) :=
  P.signed.insertBoth safe start (P.skipChecked ctx arg a i) (P.actualChecked body) tail

def serviceNecessary (safe : Safe P.claim) (start : Proof Δ (P.starts (bothSigns a y) i e))
    (ok : Proof Δ (P.signed.accepts (bothSigns a y) e)) :
    Proof Δ (P.service a (.unary .succ i) e) := by
  have v := P.signed.recover safe (P.advance start) (P.signed.inspectChecked safe ok).conjLeft
  exact rowMove (P.actualRoute a _ e).symmEq (P.negativeEq a _ e) v

end Plan

end Route
end TimeTravelZF.Arithmetic.Certificate.AnswerCode