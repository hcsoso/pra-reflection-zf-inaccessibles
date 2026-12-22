import TimeTravelZF.CertificateSessionMinimumMajorantVaultAssignment
set_option autoImplicit false
namespace TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded.Permit.Collect.Shared.Reentry.MinimumRows
open Arithmetic Arithmetic.Program PRLogic PRA
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal Script.Scan TreeScan
open TreeScan.Travel TreeScan.Travel.Agreement
open Inaccessible.Deduction.Permanent Inaccessible.Deduction.Permanent.Merge.Reserve
open History History.Generate.Command Launch.BankSeed.Numerals.Batch.Supply
open Travel.Agreement.ProofTree Travel.Agreement.ProofTree.Depth
open Inputs Inputs.Archive Inputs.Archive.Links
open Track.Batch (refAt)
open Replay Replay.SetReply Replay.SetReply.Ticket
open Replay.SetReply.Ticket.MobilePair.Left.Register (clock papers localData clauses modeAt)
open Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded (secure secureSub)
open Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded.Dynamic.Landing renaming landedAt → tripArrived
open Arithmetic.Certificate.FamilyCode renaming right → takeR
open Arithmetic.Certificate.Parameter
open Depth.Ledger
open Saved.Dependencies.Scope.Coverage.Directory.Stage.Mobile.RoofStep.Higher.Control (syncSaved)
open Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded
open Service.Regular
open Annotation (counter)
open Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded.Dynamic
variable {n k : Nat} {Δ : List (Formula n)} {g v s t table N p b : Term n}
set_option maxHeartbeats 4200000
set_option maxRecDepth 9000
set_option pp.maxSteps 270

open Service.Least (formulas replies certificates)


open Arithmetic.Certificate.Majorant
open Arithmetic.Certificate.MinimumRebuildCode (Produces)

namespace VaultBound
open MobilePair
open Vault.Lower
open Source.Quote (form)
open Library.Encode (val)
open Minimum (frame argument)
open Minimum.Reply (indexOf)
open Service.Least (rebuilt)
variable {w x y z i j f c u d labels tape log bound : Term n}
open Path.Retain
open Reindex
open Source.Quote (num)
open Annotation (origin)
variable {a lower subBody goal receiver params proofTerm : Term n}
open Vault

def treeAt (t x c : Term 4) (A : Aux.F) :=
  Minimum.answer A (Minimum.Reply.base (Annotation.frame t)) x (Service.Least.alignedTree A t x c)

def mobileRule (k : Nat) :=
  ∀ N table p b log labels tape t x c : Term 4,
  Der (fun A => mobile k N table p b log labels tape t x c (lowerAt A) (treeAt t x c A))

def guardRule (G : TagReturn.Guard) :=
  ∀ s t x c : Term 4,
  Der (fun A => guarded G s t x c (formAt A) (lowerAt A) (treeAt t x c A))

theorem assemble (k : Nat) (hm : mobileRule k)
    (hl : guardRule Left.ReserveCheck.packetGuard) (hr : guardRule (Check.packetGuard k)) :
    Der (branchLaw vaultPart k) := by
  let g := Term.var (n := 4) 0
  let v := Term.var (n := 4) 1
  let table := Term.var (n := 4) 2
  let t := Term.var (n := 4) 3
  let N := (header g).budget
  let dst := Generate.decode v
  let z := keyAt t
  let u := note z
  let s := snapshot k dst.log dst.board
  let w := Annotation.frame u
  let x := valueAt k N (fst (fst (clauses t))) (fst (snd (clauses t))) (fst (snd (snd (clauses t))))
  let c := Shelf.returnedTree k N (fst (fst (clauses t))) (fst (snd (clauses t))) (fst (snd (snd (clauses t))))
  have h := Der.fixed (σ := assignment u x c)
    (X := test k Term.var) (bridgeProof k (.var 0) (.var 1) (.var 2) (.var 3) (.var 4) (.var 5) (.var 6) (.var 7) (.var 8) (.var 9) (.var 10))
    (sizeAt u x c)
  simp only [testSub] at h
  unfold test bridge at h
  dsimp only at h
  have l := useLaw h lowerEq.cert
  have r := useLaw l goalEq.cert
  have e := useLaw r (entrySlotBound (lhs x) (indexOf w))
  have m := useLaw e (hm N table dst.log dst.board (fst (papers t)) (snd (papers t))
    (fst (localData t)) u x c)
  have q := useLaw m (hl s u x c)
  exact useLaw q (hr s u x c)

end VaultBound

end TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded.Permit.Collect.Shared.Reentry.MinimumRows
