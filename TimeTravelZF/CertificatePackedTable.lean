import TimeTravelZF.CertificatePackedPlan

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.PathFold
open Program PRLogic PRA Scan Assembly
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open TreeScan.Travel (pair fst snd)
open TreeScan.Travel.Inputs (Test.correct)
open TreeScan.Travel.Agreement.ProofTree
variable {n : Nat} {Δ : List (Formula n)} {H r d p a b x y z i : Term n}



open PRA.Specialize (closed termComp formulaComp)
open TreeScan.Travel.Inputs
namespace Packed
variable {c t : Term n}

open Template (HistoryRow)
open HistoryInduction (Language)

structure Table where
  language : Language
  measure : Program 1
  branch : Program 2
  guard : Program 1
  width : Program 1
  context : Program 1

namespace Table
variable (T : Table)

def ready (x : Term n) := Formula.eq (.unary T.guard x) .one
def checked (x c : Term n) :=
  (rules T.language).ok c (.unary T.width x) (.unary T.context x) bottom
def law (x c : Term n) := Formula.imp (T.ready x) (T.checked x c)
def schema := T.law (n := 2) (.var 0) (.var 1)
theorem free : QuantifierFree T.schema := .imp (.eq _ _) (.eq _ _)

theorem specialize (x c : Term n) : T.schema.subst (Scan.slots x c) = T.law x c := by
  simp only [schema,law,ready,checked,Rules.ok,Scan.read,seq,bottom,cons,
    Formula.subst,Term.subst_binary,Term.subst_unary,Term.subst_one,Term.subst_zero,Term.subst]
  rfl

def plan : Plan := ⟨T.measure,T.branch,Test.code T.schema⟩

def encode (h : Proof Δ (T.law x c)) : Proof Δ (T.plan.valid x c) := by
  apply (Test.correct (Scan.slots x c) T.free).give
  rw [specialize]
  exact h

def decode (h : Proof Δ (T.plan.valid x c)) : Proof Δ (T.law x c) := by
  have q := (Test.correct (Scan.slots x c) T.free).take h
  rw [specialize] at q
  exact q

def inputs := T.ready request :: T.plan.assumptions
def step := HistoryRow T.language T.inputs (.unary T.width request) (.unary T.context request) bottom

def compile (row : T.step) (x : Term n) := T.plan.run row.code x

def verify (row : T.step) (x : Term n) : Proof Δ (T.law x (T.compile row x)) :=
  T.decode (T.plan.correct row.code (T.encode (.impIntro row.check)) x)

def execute (row : T.step) (h : Proof Δ (T.ready x)) :
    HistoryRow T.language Δ (.unary T.width x) (.unary T.context x) bottom :=
  ⟨T.compile row x,(T.verify row x).impElim h⟩

end Table
end Packed
end TimeTravelZF.Arithmetic.Certificate.PathFold