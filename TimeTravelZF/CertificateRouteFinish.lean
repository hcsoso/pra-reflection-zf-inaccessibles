import TimeTravelZF.CertificateRouteSchema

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

namespace Compiler
open Concrete Enumeration
open Script.Scan (scopeValue nonzeroTerm)
open Bounds (inForm)
open PRA.Specialize (termComp formulaComp closed)
variable {m : Nat} {Γ : List (Formula 2)}


theorem original (t : Term 2) : t.subst (slots (.var 0) (.var 1)) = t := by
  have e : slots (.var (n := 2) 0) (.var 1) = Term.var := by
    funext i
    exact Fin.cases rfl (Fin.cases rfl (fun j => Fin.elim0 j)) i
  rw [e,Term.subst_var]

def limitMove (w x : Term n) {i j : Term n} (eq : Proof Δ (.eq i j)) :
    Proof Δ (.eq (Plan.flagAt (endState x w i)) (Plan.flagAt (endState x w j))) :=
  mapOne headP (mapOne headP (mapTwo (Program.recNat beginCode repeatCode) (mapOne .succ eq)
    (mapTwo .nodeCode (.refl _) eq)))

def recoverInputs (D : Concrete.Data)
    (ok : Proof Γ (Uniform.admissible (.var 0) (.var 1)))
    (eq : Proof Γ (.eq D.offsetOf (.unary .succ D.startAt)))
    (pos : Proof Γ (Enumeration.position Concrete.Data.rows D.startAt D.body))
    (valid : Proof Γ (inForm D.allowance D.body)) :
    Proof Γ (permitted (.var 0) (.var 1) D.body D.keyIndex) := by
  have off := cancelFirst (Δ := Γ) (.numeral 10) (.unary .succ D.startAt)
  have d := (mapOne .pred off).eqTrans (predSucc _)
  have bound := limitMove (.var 0) (.var 1) (off.eqTrans eq.symmEq)
  exact .conjIntro ok (.conjIntro (positionMove (.refl _) d.symmEq pos)
    (.conjIntro (Descent.widen bound.symmEq valid)
      (mapTwo .add (.refl (.numeral 10)) (mapOne .succ d.symmEq))))

namespace Layout
variable (B : Layout)

def data (r : B.localRow) := B.instantiate (introCode r.code)

def check (r : B.localRow) (ok : Proof Γ (Uniform.admissible (.var 0) (.var 1)))
    (eq : Proof Γ (.eq (B.data r).offsetOf (.unary .succ (B.data r).startAt)))
    (pos : Proof Γ (Enumeration.position Concrete.Data.rows (B.data r).startAt (B.data r).body))
    (valid : Proof Γ (inForm (B.data r).allowance (B.data r).body)) :
    Proof Γ (B.data r).checkedBranch := by
  have h := B.generate r _ _ _ _ (recoverInputs _ ok eq pos valid)
  simp only [Layout.valid,widthAt,contextAt,clauseAt,address,original] at h
  exact h

def accept (r : B.localRow) (ctx : Proof Γ (envOk (width B.trial B.base) B.context))
    (arg : Proof Γ (expression (width B.trial B.base) B.argument))
    (ok : Proof Γ (Uniform.admissible (.var 0) (.var 1))) :
    Proof Γ (B.data r).accepted := by
  let D := B.data r
  refine TreeScan.Orient.split D.accepted (.logical (.premise .zero)) ?_
  have h := locate D.plan ClaimCode.safe (PRA.under D.accepted.neg (D.contextOk ctx))
    (PRA.under _ (D.termOk arg)) D.begins (PRA.under _ (Bounds.initial ok))
    (.logical (.premise .zero))
  have row := B.check r (PRA.under _ ok) h.conjLeft.conjLeft
    h.conjLeft.conjRight.conjLeft h.conjLeft.conjRight.conjRight
  exact .absurd (h.conjRight.impElim (D.verified h.conjLeft.conjLeft row))

def finish (r : B.localRow) (ctx : Proof Γ (envOk (width B.trial B.base) B.context))
    (arg : Proof Γ (expression (width B.trial B.base) B.argument))
    (ok : Proof Γ (Uniform.admissible (.var 0) (.var 1)))
    (answer : HistoryRow B.language Γ (width B.trial B.base) B.context
      (atAddress B.trial B.argument (.unary (answers ClaimCode.generator) (.var 1)))) :
    HistoryRow B.language Γ (width B.trial B.base) B.context bottom :=
  (B.data r).refute ctx arg (B.accept r ctx arg ok) answer

end Layout

end Compiler
end Route
end TimeTravelZF.Arithmetic.Certificate.AnswerCode