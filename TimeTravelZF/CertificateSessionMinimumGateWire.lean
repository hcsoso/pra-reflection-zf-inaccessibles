import TimeTravelZF.CertificateEntryBridge
import TimeTravelZF.CertificateSessionMinimumProposal

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Parameter.Slot
open Program Stopping Coding PRLogic PRA Scan Assembly
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open TreeScan.Travel.Agreement.ProofTree.Depth.Ledger
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded.Permit renaming code → permitCode
open ScannerCode (fixedP)
variable {n k : Nat} {Δ : List (Formula n)} {S : Slot n} {x : Term n} {f : Program 1}
set_option maxRecDepth 5000
set_option maxHeartbeats 3500000

namespace MinimumGate

def row : Program 1 := rightCode.apply₁ (.proj 0)
def record : Program 1 := leftCode.apply₁ (rightCode.apply₁ (leftCode.apply₁ (rightCode.apply₁ row)))
def amount : Program 1 := leftCode.apply₁ (rightCode.apply₁ (rightCode.apply₁ record))
def need : Program 1 := Program.succ.apply₁ (gradeCode.apply₁ (leftCode.apply₁ row))
def total : Program 1 := Program.add.apply₂ need (Program.sub.apply₂ amount need)

structure Room (k : Nat) (S : Slot n) : Prop where
  wide : 3 < S.arity
  permit : peak (funded (permitCode k)) < S.arity
  upper : peak (Program.sub.apply₂ total amount) < S.arity
  lower : peak (Program.sub.apply₂ amount total) < S.arity

open compiled (three less fixed)

def checked (room : Room k S) (h : compiled S Δ x f) :
    compiled S Δ (GateCode.checked x) (funded f) := by
  have gt := room.wide
  have branch := fixed (slot := S) (Δ := Δ) .ifZero
    (Nat.lt_of_lt_of_le (by decide : peak .ifZero < 4) gt)
  have nil := fixed (slot := S) (Δ := Δ) (.zero 1)
    (Nat.lt_of_lt_of_le (by decide : peak (.zero 1) < 4) gt)
  have lo := three gt branch (fixed (Program.sub.apply₂ amount total) room.lower) h nil
  have hi := three gt branch (fixed (Program.sub.apply₂ total amount) room.upper) lo nil
  exact hi

def wrap (room : Room k S) (h : compiled S Δ x f) :
    compiled S Δ (GateCode.wrap k x) (ifOne (funded (permitCode k)) (constNat 1 1) (funded f)) := by
  have gt := room.wide
  have test := fixed (slot := S) (Δ := Δ) _ room.permit
  have one := fixed (slot := S) (Δ := Δ) (constNat 1 1)
    (Nat.lt_of_lt_of_le (by decide : peak (constNat 1 1) < 4) gt)
  have two := fixed (slot := S) (Δ := Δ) (constNat 1 2)
    (Nat.lt_of_lt_of_le (by decide : peak (constNat 1 2) < 4) gt)
  exact less gt test one (checked room h) (less gt test two one (checked room h))

def guarded (room : Room k S) (ok : S.Good Δ) (h : compiled S Δ x f) :
    compiled S Δ (RootCode.gate (GateCode.wrap k x))
      (ifOne (funded (permitCode k)) (constNat 1 1) (funded f)) := by
  let q := ifOne (funded (permitCode k)) (constNat 1 1) (funded f)
  have e : Proof Δ (.eq (GateCode.wrap k x) (S.code q)) := wrap room h
  have live : Proof Δ (symbolOk .one (GateCode.wrap k x)) :=
    (mapTwo Symbol.valid e (.refl .one)).eqTrans (Slot.valid ok q)
  exact (RootCode.yes _ _ live).eqTrans e

end MinimumGate
end TimeTravelZF.Arithmetic.Certificate.Parameter.Slot
