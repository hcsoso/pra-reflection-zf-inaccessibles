import TimeTravelZF.CertificateRootFields

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Uniform
open Program Stopping PRLogic PRA Scan Assembly Coding
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open Inaccessible Inaccessible.Induction Inaccessible.Induction.Provenance
open Deduction.Permanent.Merge.Reserve.History.Generate.Command
open Deduction.Permanent.Merge.Reserve
open Transfer.Funded (Model)
variable {n m r : Nat} {Δ : List (Formula n)}
open Layout (scheme slotsFor)
variable {k : Nat} {u : Nat → Term 2} {w a b c : Term 2} {Γ : List (Formula 2)}

open TreeScan.Travel.Agreement
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Transfer.Dest renaming inspect → oldTest

open AnswerCode (answers Correct Safe)
open Pattern (eval)
open TreeScan.Travel.Reindex (compiledTable)
variable {g : Term 2} {f : Program 1}


open FamilyCode (family inner journal familyOk familyEval)
open RootCode (root gate record rootOk gateOk recordOk)
structure Fields where
  symbol : Term 2
  test : Term 2
  log : Term 2

namespace Fields
variable (z : Fields)
def input := root width z.symbol
def property (k : Nat) := family k z.input (gate z.test) ClaimCode.generator (record (inner width) z.log)
def plan (k : Nat) (s t : Term 2) : HistoryPlan k :=
  ⟨Layout.amount k (z.input 0), z.property k, s, t⟩

def priceOk (k : Nat) (s t : Term 2) : (z.plan k s t).Price :=
  Layout.amountOk k (rootOk _ _ 0)
def propertyOk (k : Nat) (s t : Term 2) : (z.plan k s t).FamilyOk :=
  familyOk k (rootOk _ _) (gateOk _) ClaimCode.safe (recordOk _ _)

def checked (k : Nat) (s t : Term 2) (hs : (z.plan k s t).First) (ht : (z.plan k s t).Last) :
    Proof [] (unaryLaw (Checked.checker k) (atArity (Target.statement k))
      (z.plan k s t).generator) :=
  (z.plan k s t).canonical (z.priceOk k s t) (z.propertyOk k s t) hs ht

variable (k m : Nat) (M : Model) (ok : M.sentence.arity ≤ m)
def Exact (scanner : Program 3) (test : Program 1) :=
  eval (two m M.sentence.code) z.symbol = program (Transfer.Specialize.rootProgram k M.sentence ok) ∧
  eval (two m M.sentence.code) z.test = program test ∧
  eval (two m M.sentence.code) z.log =
    eval (two m M.sentence.code) (Pattern.form (slotsFor k z.input) (journal k M scanner))

theorem inputEval {scanner : Program 3} {test : Program 1} (h : z.Exact k m M ok scanner test)
    (d : Nat) :
    eval (two m M.sentence.code) (z.input d) =
      term (Pattern.up (Transfer.Funded.term k M.sentence ok) d) :=
  RootCode.rootEval _ (Transfer.Specialize.rootProgram k M.sentence ok) d rfl h.1

theorem priceEval {scanner : Program 3} {test : Program 1} (h : z.Exact k m M ok scanner test)
    (s t : Term 2) :
    eval (two m M.sentence.code) (z.plan k s t).budget =
      term (Launch.amount (.unary (M.fuel k) (Transfer.Funded.term k M.sentence ok))) :=
  Layout.amountEval k m M ((z.inputEval k m M ok h 0).trans (congrArg term (Pattern.upZero _)))

theorem propertyEval {scanner : Program 3} {test : Program 1} (h : z.Exact k m M ok scanner test) :
    let p := Transfer.Funded.term k M.sentence ok
    eval (two m M.sentence.code) (z.property k) =
      formula (Full.family M scanner p test M.sentence k (History.header (M.input k p))
        (compiledTable (M.program k) p) (Launch.amount (.unary (M.fuel k) p))).property := by
  let p := Transfer.Funded.term k M.sentence ok
  have a := z.inputEval k m M ok h
  refine familyEval k m M scanner test p a (RootCode.gateEval _ h.2.1) ClaimCode.correct ?_
  have e := h.2.2.trans (Pattern.formEval _ _ _ (Layout.slotsMatch k m M p a) _)
  exact (RootCode.recordEval _ _ rfl e).trans h.2.2

end Fields
end TimeTravelZF.Arithmetic.Certificate.Uniform