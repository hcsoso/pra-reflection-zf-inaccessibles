import TimeTravelZF.CertificateSwitchStart

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Uniform.Fields
open Program PRLogic PRA Scan Assembly Parameter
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

open TreeScan.Travel (mem)
open Inaccessible.Induction
open PRA.Specialize

def located : Formula 29 := mem (.var 10) receiverAddress

def locate : Proof [] (.imp (moving k) located) := by
  let s := baseState
  have p : Proof [moving k] (moving k) := .logical (.premise .zero)
  have h := atDestination (G := siteAt k (.var 21) (.var 27) s.current.log s.current.board s.log)
    (u := s.frame) (f := s.body) (x := s.payload) (c := s.receiverTree)
    (.conjLeft (.conjLeft p))
  exact .impIntro (.conjLeft h)

theorem locateBound : Slot.formulaPeak located < (z.frame k P).arity := by
  have gt := ((z.bind k P).room k (frameWidth k)).wide
  have base : Slot.formulaPeak FamilyCode.presence + 1 ≤ creditWidth :=
    Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)
  have cap := Nat.le_trans base (Nat.le_trans (frameCredit k) (z.frameSize k P))
  have addr : Slot.termPeak receiverAddress < 4 := by decide
  change 3 < (z.frame k P).arity at gt
  simp only [FamilyCode.presence,located,mem,Term.binary,Term.one,Term.zero,Slot.formulaPeak,
    Slot.termPeak,Slot.maximum,Fin.cases_zero,Fin.cases_succ] at cap ⊢
  omega

def location : z.conclusionAt k P.guarded located := by
  let w := z.withJournal k P.guarded
  let G := (w.retained k).opened k
  let L := Inaccessible.Induction.language k
  have p := Template.Standard.applyFixed (Template.Root.fields k width z.symbol) G (locate k)
  have h := HistoryRow.apply (Template.Row.history p L)
    (Template.Row.history ((w.retained k).movingProof k) L)
  exact HistoryRow.cast h ((z.frame k P.guarded).staticForm _ located (z.locateBound k P.guarded))

def lookupStored {n : Nat} {S : Slot 2} {Γ : List (Formula n)} {D : Formula 1} {g x : Term n}
    (v : Procedure S Γ (Stored.valid D g)) (hit : Procedure S Γ (mem g x)) :
    Procedure S Γ (Stored.check D x) := by
  have d := Procedure.allElim x v
  change Procedure S Γ ((Formula.imp _ (Stored.check D _)).instantiate x) at d
  rw [Formula.instantiate,Formula.subst,Stored.substCheck] at d
  simp only [mem,Formula.subst,Term.subst_binary,Term.subst_one,dropRise,
    Term.subst,Fin.cases_zero] at d
  exact .impElim d hit

def payment := Provenance.funded (z.ordinaryAtFrame k P) receiverAddress

def archivePayment : z.conclusionAt k P.guarded (z.payment k P.guarded) := by
  have rule : z.conclusionAt k P.guarded (.imp located (z.payment k P.guarded)) := by
    apply z.runFrame k P
    apply Procedure.impIntro
    unfold payment
    rw [← atBalance]
    exact lookupStored (.logical (.premise (.succ (.succ (.succ .zero)))))
      (.logical (.premise .zero))
  exact HistoryRow.apply rule (z.location k P)

end TimeTravelZF.Arithmetic.Certificate.Uniform.Fields
