import TimeTravelZF.CertificateLookupInduction

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.FamilyCode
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

def archive (k : Nat) (u : Nat → Term 2) (g : Term 2) (f : Program 1) :=
  logged (slotsFor k u) g (.unary (answers f) (.var 1))
def family (k : Nat) (u : Nat → Term 2) (g : Term 2) (f : Program 1) (c : Term 2) :=
  join k u (archive k u g f) (credit (slotsFor k u) g) c

def familyOk (k : Nat) (ok : ∀ d, Proof Γ (expression (Pattern.width w d) (u d)))
    (hg : Proof Γ (symbolOk .one g)) (sf : Safe f) (hc : Proof Γ (well (inner w) c)) :
    Proof Γ (well (.unary .succ w) (family k u g f c)) :=
  joinOk k ok (loggedOk (Layout.slotsOk k ok) hg (AnswerCode.answerSafe sf _ _))
    (creditOk (Layout.slotsOk k ok) hg) hc

theorem unaryEval (p : Program 1) (m e : Nat) :
    eval (two m e) (.unary p (.var 1)) = p.eval (Fin.cases e Fin.elim0) := rfl

theorem familyEval (k m : Nat) (M : Model) (scanner : Program 3) (test : Program 1)
    (p : Term n) (h : ∀ d, eval (two m M.sentence.code) (u d) = term (Pattern.up p d))
    (gate : eval (two m M.sentence.code) g = program test) (hf : Correct f)
    (file : eval (two m M.sentence.code) c =
      eval (two m M.sentence.code) (Pattern.form (slotsFor k u) (journal k M scanner))) :
    eval (two m M.sentence.code) (family k u g f c) =
      formula (Full.family M scanner p test M.sentence k (History.header (M.input k p))
        (compiledTable (M.program k) p) (Launch.amount (.unary (M.fuel k) p))).property := by
  refine exactFamily k m M scanner test p h ?_ (creditEval _ gate) file
  refine savedEval _ gate M.sentence ?_
  rw [unaryEval]
  exact AnswerCode.savedAt f hf M.sentence _ (Layout.slotsMatch k m M p h)

end TimeTravelZF.Arithmetic.Certificate.FamilyCode