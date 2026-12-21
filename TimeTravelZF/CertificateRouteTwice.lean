import TimeTravelZF.CertificateRouteTripScreen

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


open Compiler.Layout (localInputs)
open Inaccessible.Induction


open Inaccessible.Induction.Provenance.Frozen

namespace Site
variable {B : Compiler.Layout} {S : Site B} {s : Slot 2}


namespace Trip
variable {k : Nat} (p : S.Paid s) {σ : Slots 2 26}




open Pattern (extend replace)

def twice {m : Nat} (τ : Slots 2 m) : Slots 2 m := fun d => τ (2+d)

def twiceOk {m : Nat} {τ : Slots 2 m} {w : Term 2} (v : Admissible localInputs τ w) :
    Admissible localInputs (twice τ) (.unary .succ (.unary .succ w)) := by
  constructor
  · intro d i
    unfold twice
    rw [Nat.add_comm]
    exact v.up.up.valid d i.succ.succ
  · constructor
    · intro d j le i
      exact v.stable.shift (2+d) j (by omega) i
    · intro d j le i t
      exact v.stable.subst (2+d) j (by omega) i t

theorem twiceForm {m : Nat} (s : Slot 2) (τ : Slots 2 m) (A : Formula m) :
    s.form (extend (extend τ)) A.weaken.weaken = s.form (twice τ) A := by
  let f : Fin m → Term (m+2) := fun i => .var i.succ.succ
  have e : A.weaken.weaken = A.subst f := by
    rw [← Formula.subst_var A.weaken.weaken,Formula.weaken,Formula.weaken,
      Formula.subst_rename,Formula.subst_rename]
    rfl
  have l : s.plug (extend (extend τ)) f = twice τ := by
    funext d i
    change τ (d+2) i = τ (2+d) i
    rw [Nat.add_comm]
  rw [e,← s.plugForm,l]

def across {m : Nat} {w : Term 2} (s : Slot 2) (ok : s.Good Uniform.hypotheses)
    (τ : Slots 2 m) (v : Admissible localInputs (replace ρ τ) w) (A : Formula m) :
    Proof localInputs (.eq (previous (s.form τ A))
      ((relocate s).form (twice (replace ρ τ)) A)) := by
  rw [← twiceForm]
  exact bring s ok τ v A

end Trip
end Site
end Service
end Route
end TimeTravelZF.Arithmetic.Certificate.AnswerCode