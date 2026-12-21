import TimeTravelZF.CertificateRouteUseFiles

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

open Compiler.Layout (localInputs)
open TreeScan.Travel (fst snd)
open TreeScan.Travel.Inputs.Archive.Links (sourceF)
open TreeScan.Travel.Funding (required)
open Inaccessible.Induction.Provenance (pageBalance)
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Store (pageOf)
variable {m : Nat}


open Pattern (replace substExtend substCons substNum)
theorem subForm (s : Slot 2) (σ : Slots 2 m) (A : Formula m) :
    (s.form σ A).subst ρ = (relocate s).form (replace ρ σ) A := by
  induction A with
  | falsum =>
    change (bottom : Term 2).subst ρ = bottom
    simp only [bottom,substCons,Term.subst_zero]
  | eq x y =>
    change (equals (s.expr (σ 0) x) (s.expr (σ 0) y)).subst ρ = _
    simp only [equals,substCons,Term.subst_one,subExpr]
    rfl
  | conj a b l r =>
    change (Assembly.conj (s.form σ a) (s.form σ b)).subst ρ = _
    simp only [Assembly.conj,substCons,substNum,l,r]
    rfl
  | imp a b l r =>
    change (arrow (s.form σ a) (s.form σ b)).subst ρ = _
    simp only [arrow,substCons,substNum,l,r]
    rfl
  | all a h =>
    change (cons (.numeral 4) (s.form (Pattern.extend σ) a)).subst ρ = _
    rw [substCons,substNum,h,substExtend]
    rfl
  | ex a h =>
    change (cons (.numeral 5) (s.form (Pattern.extend σ) a)).subst ρ = _
    rw [substCons,substNum,h,substExtend]
    rfl

def bring (s : Slot 2) (ok : s.Good Uniform.hypotheses)
    (σ : Slots 2 m) {v : Term 2} (ad : Admissible localInputs (replace ρ σ) v) (A : Formula m) :
    Proof localInputs (.eq (Site.previous (s.form σ A))
      ((relocate s).form (Pattern.extend (Pattern.extend (replace ρ σ))) A.weaken.weaken)) := by
  let u := relocate s
  let τ := replace ρ σ
  let b := u.binders (good ok)
  have l := b.weaken (m := m) (w := v) (e := τ) ad A
  have r := b.weaken (m := m+1) (w := .unary .succ v) (e := Pattern.extend τ) ad.up A.weaken
  unfold Site.previous
  rw [subForm]
  exact (mapTwo Shift.form l.symmEq (.refl _)).eqTrans r.symmEq

def charge (z : Term n) := lower (pageBalance z) (required (sourceF z))
def localCharge := charge (.var (n := 3) 0)
def needed := lower (pageBalance (.var (n := 3) 0)) (required (.var 2))

theorem chargeWeaken (z : Term n) : (charge z).weaken = charge (rise z) := by
  simp only [Formula.weaken,charge,lower,pageBalance,pageOf,fst,snd,required,sourceF,
    Formula.rename,Term.rename_binary,Term.rename_unary,rise]

theorem chargeSub (σ : Fin 3 → Term n) :
    localCharge.subst σ = charge (σ 0) := by
  simp only [localCharge,charge,lower,pageBalance,pageOf,fst,snd,required,sourceF,
    Formula.subst,Term.subst_binary,Term.subst_unary,Term.subst]

end Service
end Route
end TimeTravelZF.Arithmetic.Certificate.AnswerCode