import TimeTravelZF.CertificateSessionMinimumGateExact
import TimeTravelZF.CertificateCapacity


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


open MinimumFold (Search)

def minimumGateCapacity (k : Nat) : Capacity (Slot.MinimumGate.Room k) := by derive_capacity

namespace Searches

structure Data where
  gate : Search 1
  next : Search 3
  selector : Search 3
  bodies : Term 2
  parameters : Term 2

variable (a : Data)

def ports (k : Nat) (P : Ports) : Ports :=
  Catalogue.synchronized a.gate k
    { P with ticket := a.next.guarded.symbol a.bodies a.parameters
             reply := a.selector.guarded.symbol a.bodies a.parameters
             minimumArity := max P.minimumArity (minimumGateCapacity k).width }
    a.bodies a.parameters

/-- Restrict only the channels used by the catalogue. The controller
    can install a scanner and reserve more space independently. -/
structure Installed (k : Nat) (P : Ports) (a : Data) : Prop where
  gate : P.unary 0 = GateCode.wrap k (RootCode.gate (a.gate.guarded.symbol a.bodies a.parameters))
  inner : P.unary 1 = a.gate.guarded.symbol a.bodies a.parameters
  ticket : P.ticket = RootCode.guardThree (a.next.guarded.symbol a.bodies a.parameters)
  reply : P.reply = RootCode.guardThree (a.selector.guarded.symbol a.bodies a.parameters)
  space : (minimumGateCapacity k).width ≤ P.minimumArity

theorem installed : Installed k (ports a k P).guarded a :=
  ⟨rfl,rfl,rfl,rfl,Nat.le_max_right _ _⟩

variable {k P a} (h : Installed k P a)
include h

theorem room : Slot.MinimumGate.Room k (z.frame k P) :=
  (minimumGateCapacity k).fits _ (Nat.le_trans h.space
    (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_left _ _)))

def ticket :
    Proof hypotheses (.eq ((z.frame k P).code ((z.bind k P).tickets k (frameWidth k)))
      (a.next.guarded.symbol a.bodies a.parameters)) := by
  unfold frame
  rw [Ports.ticketCode]
  change Proof hypotheses (.eq P.ticket _)
  rw [h.ticket]
  exact a.next.strip _ _

def reply :
    Proof hypotheses (.eq ((z.frame k P).code ((z.bind k P).replies k (frameWidth k)))
      (a.selector.guarded.symbol a.bodies a.parameters)) := by
  unfold frame
  rw [Ports.replyCode]
  change Proof hypotheses (.eq P.reply _)
  rw [h.reply]
  exact a.selector.strip _ _

def inner (gt : 3 < (z.frame k P).arity) :
    Proof hypotheses (.eq ((z.frame k P).code (z.suffixAt k P gt))
      (a.gate.guarded.symbol a.bodies a.parameters)) := by
  rw [suffixAtCode,h.inner]
  exact a.gate.strip _ _

def agreement (ok : (z.frame k P).Good hypotheses) (r : ScreenRoom k (z.frame k P)) :
    let S := z.frame k P
    let u := z.suffixAt k P r.wide
    let actual := Program.ifOne (fundedProgram (permitCode k)) (constNat 1 1) (fundedProgram u)
    Proof hypotheses (.eq (S.code (Mode.Screen.ordinary k (z.rawAt k P)))
      (S.code (Mode.Screen.ordinary k actual))) :=
  z.catalogueAgreement k P _ h.gate h.inner ok r (room z h)

omit h in
theorem realize (k : Nat) (P : Ports) (N B : Search 3) (p : Term 2) :
    ∃ (S : Search 1) (xs : Term 2) (w : Fields),
      let data : Data := ⟨S,N,B,xs,p⟩
      let Q := ports data k P
      Uniform.Matches k w ∧ w.test = Q.unary 0 ∧ Catalogue.Synchronized Q k ∧
        Installed k Q.guarded data := by
  obtain ⟨S,xs,e⟩ := Catalogue.synchronizedSearch
  let data : Data := ⟨S,N,B,xs,p⟩
  have eq : Catalogue.Synchronized (ports data k P) k := e k P p
  obtain ⟨w,m,t⟩ := Catalogue.fieldsFor k _ eq
  exact ⟨S,xs,w,m,t,eq,installed k P data⟩

end Searches
end TimeTravelZF.Arithmetic.Certificate.Uniform.Fields