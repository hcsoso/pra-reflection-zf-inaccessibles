import TimeTravelZF.CertificateRouteEvidence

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


def fixedSource (r : Action n) (d x : Term n) :
    Proof Δ (.eq (r.term d (SourceProgram.value x)) (SourceProgram.value x)) := by
  have lit := Template.Root.fixedZero (Δ := Δ) r d
  have last := (r.link d zeroCode .zero).eqTrans (mapTwo .nodeCode lit (r.empty d))
  have both := (r.link d zeroCode (cons zeroCode .zero)).eqTrans (mapTwo .nodeCode lit last)
  exact Template.Root.app r _ _ both

def shiftBindings (x : Term n) :
    Fits Δ .shift 3 (ClaimCode.bindings x) (ClaimCode.bindings x) Term.var := by
  intro d i
  refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (fun j => Fin.elim0 j))) i
  · have h := shiftVar (Δ := Δ) (2+d) (3+d)
    rw [ite_eq_left (show 2+d < 3+d by omega)] at h
    exact h
  · have h := shiftVar (Δ := Δ) (1+d) (3+d)
    rw [ite_eq_left (show 1+d < 3+d by omega)] at h
    exact h
  · exact fixedSource _ _ _

def values (z : Nat → Term n) (x : Term n) : Slots n 3 := fun d =>
  Fin.cases (z (2+d)) (Fin.cases (Pattern.index 1 d) (Fin.cases (SourceProgram.value x) Fin.elim0))

def substituteBindings {z : Nat → Term n}
    (h : ∀ d, Proof Δ (.eq (raised d t) (z d))) (x : Term n) :
    Fits Δ (.inst t) 2 (ClaimCode.bindings x) (values z x) Term.var := by
  intro d i
  refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (fun j => Fin.elim0 j))) i
  · have p := substVar (Δ := Δ) (2+d) (2+d) t
    simp only [Nat.lt_irrefl,↓reduceIte] at p
    exact p.eqTrans (h _)
  · have p := substVar (Δ := Δ) (1+d) (2+d) t
    rw [ite_eq_left (show 1+d < 2+d by omega)] at p
    exact p
  · exact fixedSource _ _ _

def keepBindings (trial : Bool) (x : Term n) (A : Formula 3) :
    Proof Δ (.eq (shifted trial (.numeral 2) (Pattern.form (ClaimCode.bindings x) A))
      (Pattern.form (ClaimCode.bindings x) A)) := by
  cases trial
  · exact .refl _
  · have p := (shiftBindings (Δ := Δ) x).formula A
    rw [Formula.subst_var,Template.Standard.pattern] at p
    exact p

def readBindings (trial : Bool) {z : Nat → Term n}
    (h : ∀ d, Proof Δ (.eq (raised d t) (z d))) (x : Term n) (A : Formula 3) :
    Proof Δ (.eq (opened trial t (.numeral 2) (Pattern.form (ClaimCode.bindings x) A))
      (Pattern.form (values z x) A)) := by
  have p := (substituteBindings h x).formula A
  rw [Formula.subst_var,Template.Standard.pattern,Template.Standard.pattern] at p
  exact (openMove _ _ (keepBindings _ _ _)).eqTrans p

end Service
end Route
end TimeTravelZF.Arithmetic.Certificate.AnswerCode