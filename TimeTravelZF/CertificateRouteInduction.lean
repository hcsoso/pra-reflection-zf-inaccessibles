import TimeTravelZF.CertificateRouteTransport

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



def invariant (x e : Term n) :=
  Formula.conj (.eq (P.current x e) (P.cursor x e))
    (.imp (envOk (P.W e) (P.G e)) (.imp (expression (P.W e) (P.T e))
      (.imp (P.accepts x e) (P.assembled x e))))

def invariantNil (e : Term n) : Proof Δ (P.invariant .zero e) := by
  refine .conjIntro (P.cursorNil e) (.impIntro (.impIntro (.impIntro ?_)))
  exact P.empty (.logical (.premise (.succ (.succ .zero))))

def invariantStep (safe : Safe P.claim) (x : Term n)
    (ih : Proof Δ (P.invariant y e)) : Proof Δ (P.invariant (cons x y) e) := by
  refine .conjIntro (P.cursorStep x ih.conjLeft) (.impIntro (.impIntro (.impIntro ?_)))
  let Γ := P.accepts (cons x y) e :: expression (P.W e) (P.T e) :: envOk (P.W e) (P.G e) :: Δ
  have ctx : Proof Γ (envOk (P.W e) (P.G e)) := .logical (.premise (.succ (.succ .zero)))
  have arg : Proof Γ (expression (P.W e) (P.T e)) := .logical (.premise (.succ .zero))
  have v := P.takeStep (Δ := Γ) (x := x) (y := y) (e := e) (.logical (.premise .zero))
  have prior : Proof Γ (P.invariant y e) := PRA.under _ (PRA.under _ (PRA.under _ ih))
  exact P.extend safe ctx arg prior.conjLeft v.conjRight
    (((prior.conjRight.impElim ctx).impElim arg).impElim v.conjLeft)

def assertion := P.invariant (.var (n := 2) 0) (.var 1)

theorem free : QuantifierFree P.assertion :=
  .conj (.eq _ _) (.imp (.eq _ _) (.imp (.eq _ _) (.imp (.eq _ _) (.eq _ _))))

theorem specialized (x e : Term n) : P.assertion.subst (slots x e) = P.invariant x e := by
  simp only [assertion,invariant,assembled,Rules.ok,Scan.read,seq,Assembly.neg,arrow,bottom,
    cons,goal,lookup,result,subAddress,output,proofAt,current,cursor,seed,accepts,flagAt,run,
    head,rest,envOk,expression,W,T,G,subWidth,Formula.subst,Term.subst_binary,
    Term.subst_unary,Term.subst_one,Term.subst_zero,numberSubst,Term.subst,slots,Fin.cases_zero]
  rfl

/-- Compile a two-argument quantifier-free assertion into the predicate
accepted by the arithmetic list induction rule. -/
def inductionOn (D : ∀ {m : Nat}, Term m → Term m → Formula m)
    (freeD : QuantifierFree (D (.var (n := 2) 0) (.var 1)))
    (subD : ∀ {j : Nat} (x e : Term j),
      (D (.var (n := 2) 0) (.var 1)).subst (slots x e) = D x e)
    (baseD : ∀ {j : Nat} {Γ : List (Formula j)} (e : Term j), Proof Γ (D .zero e))
    (stepD : ∀ {j : Nat} {Γ : List (Formula j)} (x y e : Term j),
      Proof Γ (D y e) → Proof Γ (D (cons x y) e))
    (x e : Term n) : Proof Δ (D x e) := by
  let testD := TreeScan.Travel.Inputs.Test.code (D (.var (n := 2) 0) (.var 1))
  have eqD : ∀ {j : Nat} (x e : Term j),
      TreeScan.Travel.Inputs.Test.Reflects (slots x e) testD (D x e) := by
    intro j a b
    rw [← subD]
    exact correct _ freeD
  exact (eqD x e).take (ListInduction.run testD
    (fun p => (eqD .zero p).give (baseD p))
    (fun a b p h => (eqD (cons a b) p).give (stepD a b p ((eqD b p).take h))) x e)

def checked (safe : Safe P.claim) (x e : Term n) : Proof Δ (P.invariant x e) :=
  inductionOn P.invariant P.free P.specialized P.invariantNil
    (fun a _ _ h => P.invariantStep safe a h) x e

def certify (safe : Safe P.claim) (ctx : Proof Δ (envOk (P.W e) (P.G e)))
    (arg : Proof Δ (expression (P.W e) (P.T e))) (ok : Proof Δ (P.accepts x e)) :
    Proof Δ (P.assembled x e) :=
  ((((P.checked safe x e).conjRight.impElim ctx).impElim arg).impElim ok)

def prependChecked (safe : Safe P.claim) (h : Proof Δ (P.valid x (P.cursor y e) e))
    (tail : Proof Δ (P.accepts y e)) : Proof Δ (P.accepts (cons x y) e) :=
  P.giveStep (.conjIntro tail (P.validMove (P.checked safe y e).conjLeft.symmEq h))

def inspectChecked (safe : Safe P.claim) (h : Proof Δ (P.accepts (cons x y) e)) :
    Proof Δ (.conj (P.accepts y e) (P.valid x (P.cursor y e) e)) :=
  .conjIntro (P.takeStep h).conjLeft
    (P.validMove (P.checked safe y e).conjLeft (P.takeStep h).conjRight)

end Plan

end Route
end TimeTravelZF.Arithmetic.Certificate.AnswerCode