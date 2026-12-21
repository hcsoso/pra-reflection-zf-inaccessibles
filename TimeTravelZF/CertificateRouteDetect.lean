import TimeTravelZF.CertificateRouteWitness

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



/-- A failed admission singles out a specific negative entry. No
well-formedness assumption on the enumeration is needed at this stage. -/
def counterexample (x e : Term n) :=
  let r := P.signed.remaining x e
  let u := P.signed.entryAt x e
  Formula.conj (.eq (cons u (rest r)) r)
    (.conj (.eq (head u) .zero)
      (P.service (rest u) (P.signed.failedIndex x e) e).neg)

def isolate (safe : Safe P.claim) (ctx : Proof Δ (envOk (P.W e) (P.G e)))
    (arg : Proof Δ (expression (P.W e) (P.T e)))
    (start : Proof Δ (P.starts x (.numeral 10) e))
    (no : Proof Δ (P.signed.accepts x e).neg) : Proof Δ (P.counterexample x e) := by
  have f := P.signed.locateFailure safe start no
  let u := P.signed.entryAt x e
  have sign : Proof Δ (.eq (head u) .zero) := by
    refine casesOf (zeroCases (head u)) (.logical (.premise .zero)) ?_
    exact .absurd ((PRA.under _ f.conjRight).impElim
      (P.skipAny (PRA.under _ ctx) (PRA.under _ arg) (.logical (.premise .zero)) _))
  exact .conjIntro f.conjLeft (.conjIntro sign (.impIntro
    ((PRA.under _ f.conjRight).impElim
      (P.serviceAny (PRA.under _ sign) (.logical (.premise .zero))))))

end Plan
namespace Concrete.Data
variable (D : Data) {Γ : List (Formula 2)}

def detect (ctx : Proof Γ (envOk D.w D.context)) (arg : Proof Γ (expression D.w D.argument))
    (no : Proof Γ D.accepted.neg) : Proof Γ (D.plan.counterexample rows param) :=
  D.plan.isolate ClaimCode.safe (D.contextOk ctx) (D.termOk arg) D.begins no

def certify (ctx : Proof Γ (envOk D.w D.context)) (arg : Proof Γ (expression D.w D.argument))
    (repair : Proof (D.accepted.neg :: Γ) (D.plan.counterexample rows param) →
      Proof (D.accepted.neg :: Γ) .falsum) : Proof Γ D.accepted :=
  TreeScan.Orient.split D.accepted (.logical (.premise .zero))
    (.absurd (repair (D.detect (PRA.under _ ctx) (PRA.under _ arg) (.logical (.premise .zero)))))

end Concrete.Data
end Route
end TimeTravelZF.Arithmetic.Certificate.AnswerCode