import TimeTravelZF.CertificateSessionMinimumSeedProposalBookTermsShape
set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Parameter.ScanTable.LaunchCode.ForEngine.Outer.Descent.Terms
open Program PRLogic PRA Scan Assembly
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal TreeScan
open TreeScan.Travel (fst snd pair plus)
open TreeScan.Travel.Agreement hiding project
open TreeScan.Travel.Inputs
open Inaccessible.Deduction.Permanent.Merge.Reserve.History (numberSubst)
open TupleCode (first rest)
open Uniform.Fields.SeedScanner.Sequence (headEq restEq)
open Script.Scan (nonzeroTerm liveEq needLive)
open Descend (arg deny)
open Traversal (choose)
open BodyInduction (twice minusTwo)
open ArityProgram (termArity)
variable {n m : Nat} {Δ : List (Formula n)}
variable {x y z a b c d e i f k s l t h j w u v g r B : Term n} {P : Program 2}
set_option maxRecDepth 7500
set_option maxHeartbeats 650000
set_option pp.maxSteps 140
attribute [local irreducible] Arithmetic.Certificate.program

open Descend (route)
open Test (termEq)
structure Machine where
  varStep : Term 3
  zeroStep : Term 3
  succStep : Term 3
  binaryStep : Term 3

def Machine.rules (M : Machine) : Traversal.Rules where
  degree := Test.term (route (r := 0) .zero .zero .one (.numeral 2))
  left := Test.term (route (r := 0) .zero .zero (next (.var 0)) (left (.var 0)))
  right := Test.term (right (.var 0))
  merge := Test.term (route M.varStep M.zeroStep M.succStep M.binaryStep)

variable {M : Machine}
def legalCode : Program 2 := Test.code (data (.var (n := 2) 1))
def resultCode (P : Program 2) : Program 3 := Test.code (valid P (.var 0) (.var 1) (.var 2))

def driver (P : Program 2) (M : Machine) : Driver where
  f := M.rules
  rank := tailP
  legal := legalCode
  result := resultCode P

def allow (M : Machine) (P : Program 2) (z : Term n) (h : Proof Δ (data s)) :
    Proof Δ ((driver P M).active z s) := by
  apply (Test.correct (slots z s) (dataFree (.var 1))).give
  rw [dataSub]
  exact h
def recover (h : Proof Δ ((driver P M).active z s)) : Proof Δ (data s) := by
  have e := (Test.correct (slots z s) (dataFree (.var 1))).take h
  rw [dataSub] at e
  exact e
def give (M : Machine) (h : Proof Δ (valid P z s v)) :
    Proof Δ ((driver P M).valid z s v) := by
  apply (Test.correct (Scan.inputs z s v) (validFree P (.var 0) (.var 1) (.var 2))).give
  rw [validSub]
  exact h
def take (h : Proof Δ ((driver P M).valid z s v)) : Proof Δ (valid P z s v) := by
  have e := (Test.correct (Scan.inputs z s v) (validFree P (.var 0) (.var 1) (.var 2))).take h
  rw [validSub] at e
  exact e

def deg {j : Nat} (P : Program 2) (M : Machine) (t : Proof Δ (tag s j)) :
    Proof Δ (.eq ((driver P M).degree s) (select .zero .zero .one (.numeral 2) j)) := by
  have a := routeEq (Δ := Δ) (Fin.cases s Fin.elim0) .zero .zero .one (.numeral 2)
  simp only [Term.subst_zero,Term.subst_one,numberSubst] at a
  exact a.eqTrans ((atTag t _ _ _ _).eqTrans (evaluate j _ _ _ _))

theorem nextSub (s : Term n) (σ : Fin n → Term m) :
    (next s).subst σ = next (s.subst σ) := by
  simp only [next,frame,flag,width,budget,rem,base,arg,AddressCode.liftO,
    TupleCode.first,rest,cons,Term.subst_binary,Term.subst_unary,Term.subst_zero]

theorem leftSub (s : Term n) (σ : Fin n → Term m) :
    (left s).subst σ = left (s.subst σ) := by
  simp only [left,fork,frame,flag,width,budget,rem,base,Descend.lhs,arg,AddressCode.liftO,
    TupleCode.first,rest,cons,minusTwo,Term.subst_binary,Term.subst_unary,Term.subst_zero,Term.subst_one,numberSubst]

theorem rightSub (s : Term n) (σ : Fin n → Term m) :
    (right s).subst σ = right (s.subst σ) := by
  simp only [right,fork,frame,flag,width,budget,rem,base,Descend.rhs,arg,AddressCode.liftO,
    TupleCode.first,rest,cons,minusTwo,Term.subst_binary,Term.subst_unary,Term.subst_zero,numberSubst]

def leftChild {j : Nat} (P : Program 2) (M : Machine) (t : Proof Δ (tag s j)) :
    Proof Δ (.eq ((driver P M).left s) (select .zero .zero (next s) (left s) j)) := by
  have e := routeEq (Δ := Δ) (Fin.cases s Fin.elim0) .zero .zero (next (.var 0)) (left (.var 0))
  simp only [nextSub,leftSub,Term.subst_zero,Term.subst] at e
  exact e.eqTrans ((atTag t _ _ _ _).eqTrans (evaluate j _ _ _ _))

def rightChild (P : Program 2) (M : Machine) (s : Term n) :
    Proof Δ (.eq ((driver P M).right s) (right s)) := by
  have e := termEq (Δ := Δ) (Fin.cases s Fin.elim0) (right (.var 0))
  simp only [rightSub,Term.subst] at e
  exact e

def merge {j : Nat} (P : Program 2) (M : Machine) (t : Proof Δ (tag s j)) (v w : Term n) :
    let σ := Scan.inputs s v w
    Proof Δ (.eq ((driver P M).f.instruction s v w)
      (select (M.varStep.subst σ) (M.zeroStep.subst σ) (M.succStep.subst σ) (M.binaryStep.subst σ) j)) := by
  have e := routeEq (Δ := Δ) (Scan.inputs s v w) M.varStep M.zeroStep M.succStep M.binaryStep
  exact e.eqTrans ((atTag t _ _ _ _).eqTrans (evaluate j _ _ _ _))

end TimeTravelZF.Arithmetic.Certificate.Parameter.ScanTable.LaunchCode.ForEngine.Outer.Descent.Terms
