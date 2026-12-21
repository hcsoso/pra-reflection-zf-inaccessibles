
import TimeTravelZF.CertificateScreenCases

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

open TimeTravelZF.ReflectionEngine.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded.Permit renaming combined → legacyGate
open Mode.Screen

def catalogFallback (k : Nat) :=
  Formula.imp (Mode.tag receiverAddress).neg (prior (legacyGate Mode.baseline k) receiverAddress)

def catalogLaw (k : Nat) :=
  Formula.imp (moving k) (.imp (checks k) (.imp (pages k) (.imp (catalogFallback k) (receiverOK k))))

def catalogProof : Proof [] (catalogLaw k) := by
  let Γ := [(receiverOK k).neg,catalogFallback k,pages k,checks k,moving k]
  have deny : Proof Γ (receiverOK k).neg := .logical (.premise .zero)
  have fallback : Proof Γ (catalogFallback k) := .logical (.premise (.succ .zero))
  have fields : Proof Γ (pages k) := .logical (.premise (.succ (.succ .zero)))
  have args : Proof Γ (checks k) := .logical (.premise (.succ (.succ (.succ .zero))))
  have motion : Proof Γ (moving k) := .logical (.premise (.succ (.succ (.succ (.succ .zero)))))
  have miss : Proof Γ (Mode.tag receiverAddress).neg :=
    .impIntro (.impElim (PRA.under _ deny) (Mode.allowTwo k (c := baseState.receiverTree)
      (.logical (.premise .zero))))
  have accepted := Proof.impElim fallback miss
  let s := baseState
  have exit := classifyExit (M := Mode.baseline)
    (G := siteAt k (.var 21) (.var 27) s.current.log s.current.board s.log)
    (u := s.frame) (x := s.payload) (f := s.body) (c := s.receiverTree)
    (labels := .var 17) (s := Launch.BankSeed.Numerals.Batch.Supply.snapshot k s.current.log s.current.board)
    accepted (.conjLeft (.conjLeft fields)) (.conjLeft (.conjLeft motion)) (.conjLeft args)
  exact .impIntro (.impIntro (.impIntro (.impIntro
    (.impElim (.peirce (B := .falsum)) (.impIntro (permitted k exit))))))


def receiverPorts (k : Nat) (P : Ports) : Ports :=
  { P with minimumArity := max P.minimumArity (Slot.formulaPeak (catalogLaw k) + 1) }

def fullPorts (k : Nat) (P : Ports) := (reserveScreen (receiverPorts k P) k).sized k

theorem catalogFits :
    Slot.formulaPeak (catalogLaw k) < (z.frame k (fullPorts k P).guarded).arity := by
  have a := Nat.le_max_right P.minimumArity (Slot.formulaPeak (catalogLaw k) + 1)
  have b := Nat.le_trans a (Nat.le_max_left _ (screenCapacity k).width)
  have c := Nat.le_trans b (Nat.le_max_left _ (Dynamic.Session.sessionCapacity k).width)
  exact Nat.le_trans c (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_left _ _))

def catalogRule (q : Program 1) :
    let Q := (fullPorts k P).guarded
    Procedure (z.frame k Q) [] (.imp (moving k) (.imp (checks k) (.imp (pages k)
      (.imp (prior (Mode.Screen.ordinary k q) receiverAddress) (receiverOK k))))) := by
  let Q := (fullPorts k P).guarded
  let S := z.frame k Q
  let A := prior (Mode.Screen.ordinary k q) receiverAddress
  let Γ := [A,pages k,checks k,moving k]
  have gt := ((z.bind k Q).room k (frameWidth k)).wide
  have law : Procedure S Γ (catalogLaw k) := by
    have h := Procedure.fixed (Γ := Γ) (slot := S) Term.var (catalogProof k) (z.catalogFits k P)
    rw [Formula.subst_var] at h
    exact h
  refine .impIntro (.impIntro (.impIntro (.impIntro ?_)))
  refine .impElim (.impElim (.impElim (.impElim law
    (.logical (.premise (.succ (.succ (.succ .zero))))))
    (.logical (.premise (.succ (.succ .zero))))) (.logical (.premise (.succ .zero)))) ?_
  refine .impIntro ?_
  have no : Procedure S ((Mode.tag receiverAddress).neg :: Γ) (catalog receiverAddress).neg :=
    .impIntro (.impElim (.logical (.premise (.succ .zero))) (.conjLeft (.logical (.premise .zero))))
  have e := sameTest gt (off gt (catalogRead gt receiverAddress) q (legacyGate Mode.baseline k) no)
  exact .chainEq gt (.symm gt e) (.logical (.premise (.succ .zero)))

end TimeTravelZF.Arithmetic.Certificate.Uniform.Fields