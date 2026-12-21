import TimeTravelZF.CertificateSessionReturnProper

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
open Uniform (hypotheses)
namespace Site
variable {B : Compiler.Layout} (S : Site B)


def answer (B : Compiler.Layout) :=
  atAddress B.trial B.argument (.unary (answers ClaimCode.generator) (.var 1))
def output (B : Compiler.Layout) (g a : Term 2) :=
  HistoryRow B.language hypotheses (width B.trial B.base) g a

def negate (r : S.result) : output B B.context (Assembly.neg (answer B)) := by
  have h := S.ambient.valid 0
  rw [S.context] at h
  let R := S.discharge r
  let D := B.data R
  let P := D.plan.signed
  have ok := B.accept R h S.arg (.logical (.premise .zero))
  have row := P.certify ClaimCode.safe (D.contextOk h) (D.termOk S.arg) ok
  have e := (D.addressEq (Γ := hypotheses) _).eqTrans (P.expose D.begins)
  exact D.resultRow (HistoryRow.cast ⟨_,row⟩ (Plan.negMove e.symmEq))

structure Supply (B : Compiler.Layout) where
  formula : Term 2
  wellFormed : Proof hypotheses (well (width B.trial B.base) formula)
  row : output B B.context formula

namespace Supply

def context (B : Compiler.Layout) (xs : List (Supply B)) :=
  prepend (xs.map Supply.formula) B.context
def expand (B : Compiler.Layout) (xs : List (Supply B)) : Compiler.Layout :=
  { B with context := context B xs }

def extend (xs : List (Supply B)) : Ambient hypotheses (width B.trial B.base) :=
  xs.foldr (fun x g => g.push x.wellFormed) S.ambient

theorem tail (xs : List (Supply B)) : (extend S xs).tail 0 = context B xs := by
  induction xs with
  | nil => exact S.context
  | cons x xs ih => exact congrArg (cons x.formula) ih

def add (xs : List (Supply B)) : Site (expand B xs) := ⟨extend (B := B) S xs,tail (B := B) S xs,S.arg⟩

def arrows (xs : List (Supply B)) (a : Term 2) :=
  xs.foldl (fun r x => arrow x.formula r) a

def abstractRows {a : Term 2} (xs : List (Supply B)) (r : output B (context B xs) a) :
    output B B.context (arrows xs a) := by
  match xs with
  | [] => exact r
  | _ :: xs => exact abstractRows xs (HistoryRow.discharge r)

def supply {a : Term 2} (xs : List (Supply B)) (r : output B B.context (arrows xs a)) :
    output B B.context a := by
  match xs with
  | [] => exact r
  | x :: xs => exact HistoryRow.apply (supply (a := arrow x.formula a) xs r) x.row

def finish (xs : List (Supply B)) (r : (add S xs).result)
    (read : output B B.context (answer B)) : output B B.context bottom :=
  HistoryRow.apply (supply xs (abstractRows xs ((add S xs).negate r))) read

end Supply

end Site
end Service
end Route
end TimeTravelZF.Arithmetic.Certificate.AnswerCode