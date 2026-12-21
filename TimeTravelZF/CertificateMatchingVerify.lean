import TimeTravelZF.CertificateMatchingBuild

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.ClaimCode
open Program Stopping Coding PRLogic PRA Scan Scan.MP Assembly
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open Inaccessible.Induction
open Indexed (W X fetch scan atKey evalScan)
open Target (choice choose previous previousL previousR cEq wrapEq pairEq)
variable {n : Nat} {Δ : List (Formula n)} {w x y a b d i : Term n}

namespace Matching
open Template (Row)
open TreeScan.Travel.Inputs (Test.termEq)
open Inaccessible.Deduction.Permanent.Merge.Reserve.History (numberSubst)
variable {g p j k : Term n}
set_option maxHeartbeats 1500000


open TreeScan
open Path.ArithmeticRead (directValid)
open Path (fromEnv packed component componentOk)
open AnswerCode.Route.Service (numeralStep)
variable {t z f : Term n}

namespace Rebuild
variable {q : Term n}

theorem subNumbers {m : Nat} (σ : Fin n → Term m) :
    (numbers f).subst σ = numbers (f.subst σ) := by
  simp only [numbers,Path.unary,appCode,cons,Term.subst_binary,Term.subst_one,
    Term.subst_zero,numberSubst]

theorem subTarget {m : Nat} (σ : Fin n → Term m) :
    (target f y a i).subst σ = target (f.subst σ) (y.subst σ) (a.subst σ) (i.subst σ) := by
  simp only [target,linksAt,subNumbers,extend,TupleSyntax.bin,Path.packed,SourceProgram.Checked.combine,
    appCode,cons,Term.subst_ternary,Term.subst_binary,Term.subst_unary,Term.subst_one,
    Term.subst_zero,numberSubst]

theorem subInput {m : Nat} (σ : Fin n → Term m) :
    (input w g f y a k p).subst σ =
      input (w.subst σ) (g.subst σ) (f.subst σ) (y.subst σ) (a.subst σ) (k.subst σ) (p.subst σ) := by
  simp only [input,envOk,expression,checked,seq,linksAt,cons,Formula.subst,subNumbers,
    Term.subst_binary,Term.subst_unary,Term.subst_ternary,Term.subst_one]

theorem subAdditional {m : Nat} (σ : Fin n → Term m) :
    (additional j q w g f y a k p).subst σ =
      additional (j.subst σ) (q.subst σ) (w.subst σ) (g.subst σ) (f.subst σ) (y.subst σ)
        (a.subst σ) (k.subst σ) (p.subst σ) := by
  simp only [additional,lower,checked,seq,cons,Formula.subst,subInput,subTarget,
    Term.subst_binary,Term.subst_unary]

def atStart (h : Proof Δ (input w g f y a k p)) :
    Proof Δ (checked (build .zero w g f y a k p) w g (target f y a .zero)) := by
  let σ := params w g f y a k p
  have u : Proof Δ (baseInput.subst σ) := by
    rw [baseInput,subInput]
    exact h
  have r := baseRow.runAt σ u
  rw [subTarget,Term.subst_zero] at r
  exact (mapOne (course Base.proofStep)
    (Proof.equation (.recZero baseRow.programOf stepRow.programOf σ))).eqTrans r

def atStep (h : Proof Δ (additional j (build j w g f y a k p) w g f y a k p)) :
    Proof Δ (checked (build (.unary .succ j) w g f y a k p) w g
      (target f y a (.unary .succ j))) := by
  let ρ := params w g f y a k p
  let σ : Fin 9 → Term n := Fin.cases j (Fin.cases (build j w g f y a k p) ρ)
  have u : Proof Δ (stepInput.subst σ) := by
    rw [stepInput,subAdditional]
    exact h
  have r := stepRow.runAt σ u
  rw [subTarget,Term.subst_unary] at r
  exact (mapOne (course Base.proofStep)
    (Proof.equation (.recSucc baseRow.programOf stepRow.programOf ρ j))).eqTrans r

end Rebuild

end Matching
end TimeTravelZF.Arithmetic.Certificate.ClaimCode