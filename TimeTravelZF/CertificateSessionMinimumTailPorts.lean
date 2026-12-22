import TimeTravelZF.CertificateSessionMinimumSearchPorts
import TimeTravelZF.CertificateSessionMinimumOpaqueCodes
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


open Dynamic.Session.MinimumBody.Opaque (Codes Tail)
namespace Searches

variable (C : Codes) (xs p : Term 2)

def data : Data :=
  ⟨Search.legacy C.gate,⟨.zero 3,C.check,C.next⟩,⟨.zero 3,C.physical,C.resume⟩,xs,p⟩

def markers (gt : 3 < (z.frame k P).arity) : Tail :=
  ⟨z.suffixAt k P gt,(z.bind k P).tickets k (frameWidth k),(z.bind k P).replies k (frameWidth k)⟩

variable {k P C xs p}

def marked (h : Installed k P (data C xs p)) (gt : 3 < (z.frame k P).arity) :
    C.AtTail (z.frame k P) hypotheses xs p (markers z k P gt) :=
  ⟨(inner z h gt).symmEq,(ticket z h).symmEq,(reply z h).symmEq⟩

end Searches
end TimeTravelZF.Arithmetic.Certificate.Uniform.Fields
