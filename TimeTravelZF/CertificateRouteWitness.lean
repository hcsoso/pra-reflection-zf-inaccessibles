import TimeTravelZF.CertificateRouteFault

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
def unpack (h : Proof Δ (Formula.eq x .zero).neg) :
    Proof Δ (.eq (cons (head x) (rest x)) x) := by
  let σ : Fin 1 → Term n := Fin.cases x Fin.elim0
  have l : Proof Δ (.eq (head x) (.unary .leftCode (.unary .pred x))) :=
    unaryComp .leftCode .pred σ (.refl _)
  have r : Proof Δ (.eq (rest x) (.unary .rightCode (.unary .pred x))) :=
    unaryComp .rightCode .pred σ (.refl _)
  exact (mapTwo .nodeCode l r).eqTrans (PairRange.nonempty h)

def entryAt (x e : Term n) := head (P.remaining x e)
def failedIndex (x e : Term n) := Term.binary .add (.numeral 10) (P.offset x e)

def witness (x e : Term n) :=
  let r := P.remaining x e
  Formula.conj (.eq (cons (head r) (rest r)) r)
    (P.obligation (P.entryAt x e) (P.failedIndex x e) e).neg

def locateFailure (safe : Safe P.claim) (start : Proof Δ (P.starts x (.numeral 10) e))
    (no : Proof Δ (P.accepts x e).neg) : Proof Δ (P.witness x e) := by
  let r := P.remaining x e
  have f := P.findFault no
  have z : Proof Δ (Formula.eq r .zero).neg :=
    .impIntro ((PRA.under _ f.conjRight.conjLeft).impElim
      (P.acceptsMove (.logical (.premise .zero)) (P.acceptNil e)))
  have eq := unpack z
  have count := start.eqTrans ((mapTwo .add (.refl _) f.conjLeft).eqTrans
    ((addAssoc _ _ _).symmEq.eqTrans (mapTwo .add (.refl _) (mapOne Lists.size eq.symmEq))))
  refine .conjIntro eq (.impIntro ?_)
  exact (PRA.under _ f.conjRight.conjLeft).impElim (P.acceptsMove (PRA.under _ eq.symmEq)
    (P.insert safe (PRA.under _ count) (.logical (.premise .zero))
      (PRA.under _ f.conjRight.conjRight)))

def skipAny (ctx : Proof Δ (envOk (P.W e) (P.G e)))
    (arg : Proof Δ (expression (P.W e) (P.T e)))
    (h : Proof Δ (.eq (head x) (.unary .succ y))) (i : Term n) :
    Proof Δ (P.signed.obligation x i e) := by
  let σ : Fin 3 → Term n := Fin.cases x (Fin.cases i (Fin.cases e Fin.elim0))
  have v : Proof Δ (.eq (.app (.proj 0) σ) x) := .equation (.proj 0 σ)
  have code := takeSucc routeSign P.actual P.skipProgram σ
    ((unaryComp tailP _ σ v).eqTrans h) (P.skipEq x i e)
  have sel : Proof Δ (.eq (selected P.claim x) bottom) :=
    (mapThree .ifZero h (.refl _) (.refl _)).eqTrans (succBranch _ _ _)
  have form : Proof Δ (.eq (P.atIndex x i e) (Assembly.conj (P.keyAt i e) bottom)) :=
    (addressMove _ _ (pairMove 2 (.refl _) sel)).eqTrans
      ((pairEq _ _ _ _).eqTrans (pairMove 2 (.refl _) (bottomEq _ _)))
  exact rowMove code form.symmEq (discardOk P.language ctx (P.keyWell arg i))

def serviceAny (h : Proof Δ (.eq (head x) .zero))
    (ok : Proof Δ (P.service (rest x) i e)) :
    Proof Δ (P.signed.obligation x i e) := by
  let σ : Fin 3 → Term n := Fin.cases x (Fin.cases i (Fin.cases e Fin.elim0))
  have v : Proof Δ (.eq (.app (.proj 0) σ) x) := .equation (.proj 0 σ)
  have j : Proof Δ (.eq (.app (.proj 1) σ) i) := .equation (.proj 1 σ)
  have k : Proof Δ (.eq (.app (.proj 2) σ) e) := .equation (.proj 2 σ)
  have code := takeZero routeSign P.actual P.skipProgram σ
    ((unaryComp tailP _ σ v).eqTrans h)
    (ternaryComp P.branch _ _ _ σ (unaryComp headP _ σ v) j k)
  have sel : Proof Δ (.eq (selected P.claim x) (.unary P.claim (rest x))) :=
    (mapThree .ifZero h (.refl _) (.refl _)).eqTrans (zeroBranch _ _)
  have form : Proof Δ (.eq (P.atIndex x i e) (P.required (rest x) i e)) :=
    (addressMove _ _ (pairMove 2 (.refl _) sel)).eqTrans (pairEq _ _ _ _)
  exact rowMove code form.symmEq ok

end Plan

end Route
end TimeTravelZF.Arithmetic.Certificate.AnswerCode