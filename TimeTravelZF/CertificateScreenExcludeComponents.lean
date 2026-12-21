import TimeTravelZF.CertificateScreenExcludeDestination

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Uniform.Fields
open Program Stopping PRLogic PRA Scan Assembly Parameter
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open Slot (Ports formulaPeak)
open FamilyCode (ready grade moving physical pages checks)
open Inaccessible.Induction.Provenance
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Transfer.Dest renaming inspect → oldTest, sites → oldSites
variable (z : Fields) (k : Nat) (P : Ports)


open Inaccessible.Deduction.Permanent.Merge.Reserve
open History.Generate.Command
open Restart.Cutoff.Guarded
variable {m n j : Nat}
set_option maxHeartbeats 4000000
open TimeTravelZF.ReflectionEngine.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded.Permit renaming combined → legacyGate
open Template (HistoryRow)
open ScannerCode (fixedP)
open Slot.compiled (three fixed)


open Mode.Screen
open Slot.compiled (less)
open TreeScan.Travel.Agreement.ProofTree.Depth.Ledger

open Slot.compiled (siteInput siteIndex)
open Slot (termPeak)


open Template.Bundle (Family)
open Template (pairMove)
open Inaccessible.Induction
open FamilyCode (inspectAtomOk inner)

open Template.Bundle (frontOk)
open JournalExtension (book)
open ClaimCode.Path.ArithmeticRead (direct)
variable (ok : (z.frame k P).Good hypotheses) (room : ScreenRoom k (z.frame k P))

def nextVectorOk {t x : Term 2}
    (ht : Proof hypotheses (expression (inner width) t))
    (hx : Proof hypotheses (expression (inner width) x)) :
    ∀ i, Proof hypotheses (expression (inner width) (z.nextVector k t x i)) :=
  fun i => Pattern.exprProof _ (Template.Bundle.frontOk hx
    (fun j => Template.Bundle.frontOk ht (z.afterOpeningOk k) (Family.skipOld j))) (Layout.pattern k i)

def excludeComponents {t x l : Term 2}
    (ht : Proof hypotheses (expression (inner width) t))
    (hx : Proof hypotheses (expression (inner width) x))
    (hl : Proof hypotheses (expression (inner width) l))
    (edge : z.savedRow k P ((Family.plain (Δ := hypotheses) (Family.transition k)).atArgs
      (Template.Bundle.front t (z.afterOpening k))))
    (legal : z.savedRow k P ((Family.plain (Δ := hypotheses) (Family.legalNext k)).atArgs
      (Template.Bundle.front t (z.afterOpening k)))) :
    let u := z.nextVector k t x
    z.savedRow k P (equals l (u 10)) →
    z.savedRow k P (book l (z.priorTest k) (.unary (AnswerCode.answers ClaimCode.generator) (.var 1))) →
    z.savedRow k P (Pattern.form (direct u) (ready k)) →
    z.savedRow k P (Pattern.form (direct u) (grade k)) →
    z.savedRow k P ((z.cashFamily k P ok).atArgs u) →
    z.savedRow k P (Pattern.form (direct u) (moving k)) →
    z.savedRow k P (Pattern.form (direct u) (physical k)) →
    z.savedRow k P ((z.journalFamily k P ok).atArgs u) →
    z.savedRow k P (Pattern.form (direct u) (pages k)) →
    z.savedRow k P (Pattern.form (direct u) (checks k)) →
    (z.savedFields k P).OpenCase k := by
  intro u e src r g paid m ph j pg ck
  exact z.excludeDestination k P ok room ht hx edge legal
    (Family.assembleData (z.priorClosed k) answerClosed k (z.cashFamily k P ok)
      (z.journalFamily k P ok) (((z.savedFields k P).opened k).valid 0)
      (z.nextVectorOk k ht hx) hl e src r g paid m ph j pg ck)

end TimeTravelZF.Arithmetic.Certificate.Uniform.Fields