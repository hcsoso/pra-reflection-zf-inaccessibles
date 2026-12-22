import TimeTravelZF.CertificateSessionMinimumSeedCargoWidth
import TimeTravelZF.CertificateSessionMinimumSeedCargoJournal
import TimeTravelZF.CertificateSessionMinimumSeedLaunchBaseAvailable
import TimeTravelZF.CertificateSessionMinimumSeedLaunchSitesOld

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Uniform.Fields
open Program PRLogic PRA Parameter
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open Slot (Ports)
open Template (Ambient HistoryRow)
open Inaccessible.Induction (language)
open Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded (SeedRoom)
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded.ArithmeticSeed
open SeedInput (withFormula withFormulaOk)
open TreeScan TreeScan.Travel
namespace LaunchBase
variable (z : Fields) (k : Nat) (P : Ports)
set_option maxRecDepth 9000
set_option maxHeartbeats 800000

theorem journalSub (fuel : Program 1) (scanner : Program 3) :
    (Symbolic.journal fuel scanner (.var 20) (.var 10)).subst (baseVector k) =
      Symbolic.journal fuel scanner (.var 1) (baseVector k 10) := by
  simp only [Symbolic.journal,Inputs.Archive.Entries.allAt,Inputs.passes,Inputs.bad,Travel.pair,size,
    Formula.subst,Term.subst_binary,Term.subst_unary,Term.subst_zero]
  rfl

def journalAt {S : Slot 2} (G : Ambient hypotheses width) (ok : S.Good hypotheses)
    (h : cargoWidth k ≤ S.arity) (fuel : Program 1) (scanner : Program 3) :
    HistoryRow (language k) hypotheses width (G.tail 0)
      (S.form (z.physicalSlots k) (Symbolic.journal fuel scanner (.var 20) (.var 10))) := by
  obtain ⟨room, _, cap⟩ := cargoRoom (S := S) h
  let σ := withFormula z k
  let rule := (BaseProof.journalRoot room fuel scanner).run ok (withFormulaOk z k) G
  have same := sameForm S (Pattern.plug σ (baseVector k)) (S.plug σ (baseVector k))
    (fun d i => S.staticTerm (σ d) _ (cap i)) (Symbolic.journal fuel scanner (.var 20) (.var 10))
  rw [← physical, S.plugForm, journalSub] at same
  exact (rule.history _).cast same.symmEq

def restoreJournal {S : Slot 2} (room : SeedRoom k S) (fuel : Program 1) (scanner : Program 3) :
    Procedure S [] (.imp (BaseProof.core k)
      (.imp (Symbolic.journal fuel scanner (.var 20) (.var 10))
        (.conj (Symbolic.saved k fuel scanner) (FamilyCode.pages k)))) := by
  refine .impIntro (.impIntro ?_)
  exact NumericalReply.Checked.replaceJournal (J := .eq .zero .zero) (k := k)
    (N := .var 21) (table := .var 27) (p := .var 0) (b := .var 1) (labels := .var 17)
    (tape := .var 18) (log := .var 10) (shelf := .var 19)
    (K := Symbolic.journal fuel scanner (.var 20) (.var 10)) room.wide
    (.logical (.premise (.succ .zero))) (.logical (.premise .zero))

def cargo (w : Fields) (G : Ambient hypotheses width) (ok : (w.frame k P).Good hypotheses)
    (h : cargoWidth k ≤ (w.frame k P).arity) :
    HistoryRow (language k) hypotheses width (G.tail 0)
      ((w.frame k P).form (z.physicalSlots k)
        (Fields.sourceCargo k (w.cost k P) (w.scanAt k P))) := by
  let S := w.frame k P
  obtain ⟨room, cap, _⟩ := cargoRoom (S := S) h
  let fixed := Template.Standard.applyFixed (withFormulaOk z k) G (BaseProof.supply k)
  have data := transfer z k (S := S) G cap
    (HistoryRow.apply (fixed.history _) ((SeedLaunch.paid z k G).history _))
  let rule := (restoreJournal k room (w.cost k P) (w.scanAt k P)).run ok (z.physicalValid k) G
  rw [← subCargo]
  exact head z k P w G (HistoryRow.apply (HistoryRow.apply (rule.history _) data)
    (journalAt z k G ok h (w.cost k P) (w.scanAt k P)))

end LaunchBase

end TimeTravelZF.Arithmetic.Certificate.Uniform.Fields
