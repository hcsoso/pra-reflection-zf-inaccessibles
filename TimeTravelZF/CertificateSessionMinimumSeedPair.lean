import TimeTravelZF.CertificateSessionMinimumSeedPack
set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.MinimumFold.Pack
open Program PRLogic PRA Scan Assembly Parameter
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded.Dynamic.Session.MinimumBody.Opaque (Codes)
open Uniform (hypotheses width)
open Uniform.Fields
open Admission.Verify.Issue.Journal.Return.Blueprint
open AnswerCode.Route.Service.Site
open AnswerCode.Route.Service.Site.Trip.Issued
open Template (Ambient)
open Template.Standard (Admissible)
open Pattern (Slots extend)
set_option maxHeartbeats 100000
set_option maxRecDepth 2200
set_option pp.maxSteps 70


open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded.Permit
open Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded.Dynamic.Session
open Inaccessible.Induction.Provenance
open Restart.Cutoff.Guarded Dynamic
open Uniform.Fields.Searches (Installed data)
variable (k : Nat) (C : Codes) (P : Slot.Ports) (z : Uniform.Fields) (scan : Term 2 → Term 2)
variable (rest back : Program 3) (orig : Term 29)


open Inaccessible.Induction (language)

variable (R : Program 2) (F : OpenData 33) (raw : Term 2)


namespace Physical


namespace Setup
variable (b : Setup) (a : SeedArgs) (σ : Slots 2 29) (seed : Term 2 → Term 2)
variable (v : Admissible hypotheses σ Uniform.width)
variable (H : OpenData 33)

def firstScan (xs : Term 2) := (b.seedSymbols a σ seed xs).scan

def seedValid := SeedTemplate b.k b.C b.ports b.z (b.firstScan a σ seed) b.rest b.back H a σ v

theorem existsTemplate (e : Expressible b.scannerProof) (f : Expressible seed) :
    ∃ U, b.seedValid a σ seed v U := by
  refine seedTemplate b.k b.C b.ports b.z (b.firstScan a σ seed) b.rest b.back a σ v ?_
  have eq : b.firstScan a σ seed = scanning b.k b.C b.ports b.z b.rest b.back b.orig b.scan
      (b.jointly a σ seed).scannerProof := funext (pairedScan b.k b.C b.ports b.z b.readerSend b.readerReply b.orig b.scan b.scannerProof (extend (extend σ)) (b.seedAssumptions a) seed)
  rw [eq]
  exact candidateScan b.k b.C b.ports b.z b.readerSend b.readerReply b.orig b.scan
    (b.jointly a σ seed).scannerProof
    (secureExpr b.k b.C b.ports b.z b.scan b.scannerProof (extend (extend σ))
      (b.seedAssumptions a) seed e f)

/-- First check the seed context. Return may discard the entire list. -/
def screened := { b with raw := b.selected H }

def acceptedAt (xs : Term 2) :=
  Filter.good Candidate.base (Candidate.check b.scheme b.restart) xs
    (Candidate.parameter (Pack.program b.k b.C H.build) xs input)

def retained (V : OpenData 33) :
    Proof hypotheses (b.acceptedAt H ((b.screened H).selected V)) :=
  Candidate.retain (Candidate.check b.scheme b.restart) (Pack.program b.k b.C H.build)
    (Candidate.check b.scheme b.restart) (Pack.program b.k b.C V.build)
    (b.selected H) input (Candidate.accept (Candidate.check b.scheme b.restart) (Pack.program b.k b.C H.build) b.raw input)

end Setup
end Physical
end TimeTravelZF.Arithmetic.Certificate.MinimumFold.Pack
