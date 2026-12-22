import TimeTravelZF.CertificateScreenInspection
import TimeTravelZF.CertificateSessionMinimumGateWire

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
set_option maxHeartbeats 3800000


open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded.Permit renaming code → permitCode
open TreeScan.Travel.Agreement.ProofTree.Depth.Ledger renaming funded → fundedProgram
open Mode.Screen
open Slot.compiled (fixed)
set_option maxRecDepth 5000

/-- Keep the inner catalogue and the gate which checks its credit in
    adjacent unary channels. All other data are preserved. -/
def cataloguePorts (k : Nat) (P : Ports) (x : Term 2) : Ports :=
  { P with unary := fun
    | 0 => GateCode.wrap k (RootCode.gate x)
    | 1 => x
    | i+2 => P.unary (i+2) }

def suffixAt (gt : 3 < (z.frame k P).arity) :=
  Slot.unaryMark (.proj (⟨3,gt⟩ : Fin (z.frame k P).arity))

theorem suffixAtCode (gt : 3 < (z.frame k P).arity) :
    (z.frame k P).code (z.suffixAt k P gt) = RootCode.gate (P.unary 1) :=
  Slot.markCode _ _

def catalogueAgreement (x : Term 2)
    (h : P.unary 0 = GateCode.wrap k (RootCode.gate x)) (i : P.unary 1 = x)
    (ok : (z.frame k P).Good hypotheses)
    (room : ScreenRoom k (z.frame k P))
    (fuel : Slot.MinimumGate.Room k (z.frame k P)) :
    let S := z.frame k P
    let inner := z.suffixAt k P room.wide
    let actual := Program.ifOne (fundedProgram (permitCode k)) (constNat 1 1) (fundedProgram inner)
    Proof hypotheses (.eq (S.code (Mode.Screen.ordinary k (z.rawAt k P)))
      (S.code (Mode.Screen.ordinary k actual))) := by
  let S := z.frame k P
  let inner := z.suffixAt k P room.wide
  have mark : Slot.compiled S hypotheses (RootCode.gate x) inner := by
    unfold Slot.compiled S inner
    rw [suffixAtCode,i]
    exact .refl _
  have whole := Slot.MinimumGate.guarded fuel ok mark
  have legacy := z.ordinaryAgreement k P room
  have rhs := selectUnary room.wide (fixed catalogTest room.catalog) whole (fixed _ room.fallback)
  unfold Slot.compiled ordinaryCode at legacy
  rw [h] at legacy
  exact legacy.symmEq.eqTrans rhs

end TimeTravelZF.Arithmetic.Certificate.Uniform.Fields
