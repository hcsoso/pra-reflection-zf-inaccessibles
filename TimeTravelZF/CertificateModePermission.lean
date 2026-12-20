import TimeTravelZF.CertificateModeSwitch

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

open TreeScan TreeScan.Travel TreeScan.Travel.Inputs.Archive.Links
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded.ArithmeticSeed (rebuilt twin denialOk)
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded.ArithmeticSeed renaming empty → seedEmpty, insert → seedInsert
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested (data leaf)
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Refill renaming allowed → receiverAllowed
open Template (HistoryRow Row)

def receiverProof : Proof [] (receiverLaw k) := by
  let Γ := [(receiverOK k).neg,fallbackAt k,pages k,checks k,moving k]
  have deny : Proof Γ (receiverOK k).neg := .logical (.premise .zero)
  have fallback : Proof Γ (fallbackAt k) := .logical (.premise (.succ .zero))
  have fields : Proof Γ (pages k) := .logical (.premise (.succ (.succ .zero)))
  have args : Proof Γ (checks k) := .logical (.premise (.succ (.succ (.succ .zero))))
  have motion : Proof Γ (moving k) := .logical (.premise (.succ (.succ (.succ (.succ .zero)))))
  have miss : Proof Γ (Mode.tag receiverAddress).neg :=
    .impIntro (.impElim (PRA.under _ deny) (Mode.allowTwo k (c := baseState.receiverTree)
      (.logical (.premise .zero))))
  have accepted := Proof.impElim fallback (Mode.outside miss)
  let s := baseState
  have exit := classifyExit (M := Mode.baseline)
    (G := siteAt k (.var 21) (.var 27) s.current.log s.current.board s.log)
    (u := s.frame) (x := s.payload) (f := s.body) (c := s.receiverTree)
    (labels := .var 17) (s := Launch.BankSeed.Numerals.Batch.Supply.snapshot k s.current.log s.current.board)
    accepted (.conjLeft (.conjLeft fields)) (.conjLeft (.conjLeft motion)) (.conjLeft args)
  exact .impIntro (.impIntro (.impIntro (.impIntro
    (.impElim (.peirce (B := .falsum)) (.impIntro (permitted k exit))))))

theorem receiverBound : Slot.formulaPeak (receiverLaw k) + 1 ≤ frameWidth k :=
  (Nat.le_trans (Nat.le_trans (Nat.le_trans (Nat.le_trans (Nat.le_trans (Nat.le_trans (Nat.le_trans (Nat.le_trans (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)) (Nat.le_max_right _ _)) (Nat.le_max_right _ _)) (Nat.le_max_right _ _)) (Nat.le_max_right _ _)) (Nat.le_max_right _ _)) (Nat.le_max_right _ _)) (Nat.le_max_right _ _)) (Nat.le_max_right _ _))

def selectedReceiver (q : Program 1) := prior (Mode.choose k q) receiverAddress

def selectedRule (q : Program 1) :
    Procedure (z.frame k P) (z.premises k P) (.imp (selectedReceiver k q) (receiverOK k)) := by
  have gt := ((z.bind k P).room k (frameWidth k)).wide
  have law : Procedure (z.frame k P) (selectedReceiver k q :: z.premises k P) (receiverLaw k) := by
    have h := Procedure.fixed (Γ := selectedReceiver k q :: z.premises k P)
      (slot := z.frame k P) Term.var (receiverProof k)
      (Nat.le_trans (receiverBound k) (z.frameSize k P))
    rw [Formula.subst_var] at h
    exact h
  refine .impIntro (.impElim (.impElim (.impElim (.impElim law ?_) ?_) ?_) ?_)
  · exact .logical (.premise (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))
  · exact .logical (.premise (.succ (.succ (.succ (.succ .zero)))))
  · exact .logical (.premise (.succ (.succ (.succ (.succ (.succ .zero))))))
  · exact .impIntro (.impElim (.impElim (Mode.onMiss gt k q)
      (.logical (.premise .zero))) (.logical (.premise (.succ .zero))))

def checkedReceiver (q : Program 1) :
    z.conclusionAt k P.guarded (.imp (selectedReceiver k q) (receiverOK k)) :=
  z.runFrame k P (z.selectedRule k P.guarded q)

def returnOnSelection (q : Program 1) (rest fallback : Program 3) (orig : Term 29)
    (accepted : z.conclusionAt k P.guarded (selectedReceiver k q)) :
    z.conclusionAt k P.guarded (z.initialReturn k P.guarded rest fallback orig) :=
  z.returnAtReceiver k P rest fallback orig
    (HistoryRow.apply (z.checkedReceiver k P q) accepted)

end TimeTravelZF.Arithmetic.Certificate.Uniform.Fields
