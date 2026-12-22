import TimeTravelZF.CertificateSessionMinimumSeedScannerEngineTransport
import TimeTravelZF.CertificateSessionMinimumSeedLaunchBaseScanner
import TimeTravelZF.CertificateSessionMinimumSeedScannerJoint
set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Uniform.Fields.SeedScanner
open Program Stopping PRLogic PRA Scan Assembly Coding Parameter
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open Inaccessible.Induction Inaccessible.Induction.Provenance
open Pattern (Slots Matches eval up)
open Template.Standard (Admissible)
open ClaimCode.Path.ArithmeticRead (direct directValid)
open SeedInput
variable {n m r : Nat} {Δ : List (Formula n)}
set_option maxRecDepth 9000
set_option maxHeartbeats 1000000

open MinimumFold (Proposal)
open MinimumFold.Pack (proposalSymbols originalCode)
open Slot.Launch (combined symbols)
open Template (HistoryRow)


namespace Engines
variable (E : Engines)

variable (z : Fields) (k : Nat) (P : Slot.Ports) (rest fallback : Program 3)
  (orig : Term 29) (u : Term 2) (τ : Slots 2 31) (Λ : List (Formula 31)) (r s : Term 2)

def backProposal := z.sample k P rest fallback orig (E.guardedScan k u) r
def frontProposal := LaunchLog.seedCheck (Reader.fields z k P) k (Reader.frame k P)
  τ Λ (symbols (E.guardedScan k u)) (combined 29) s

def choice := proposalSymbols k P z rest fallback orig (E.guardedScan k u)
  (originalCode k P z (E.guardedScan k u) τ Λ r s)

def jointChoice
    (back : let p := E.backProposal z k P rest fallback orig u r
            Proof hypotheses (.eq p.observed p.expected))
    (front : let p := E.frontProposal z k P u τ Λ s
             Proof hypotheses (.eq p.observed p.expected)) :
    Proof hypotheses (.eq (E.guardedScan k u)
      (RootCode.guardThree (E.choice z k P rest fallback orig u τ Λ r s).scan)) := by
  let c := E.guardedScan k u
  let a := originalCode k P z c τ Λ r s
  let p := z.sample k P rest fallback orig c a
  have eq : Proof hypotheses (.eq a r) :=
    RootCode.yes _ _ (pass (E.frontProposal z k P u τ Λ s) front)
  have e : Proof hypotheses (.eq p.observed p.expected) :=
    (mapOne (course (Scan.step (rules (language k)).scanner)) eq).eqTrans back
  have same := LaunchLog.scanChoice (symbols c) (combined 29) (pass p e)
  have ok := E.scanPass (Γ := hypotheses) k u
  exact ok.symmEq.eqTrans (Slot.PortAgreement.protect (ok.symmEq.eqTrans same))

end Engines
end TimeTravelZF.Arithmetic.Certificate.Uniform.Fields.SeedScanner


namespace TimeTravelZF.Arithmetic.Certificate.MinimumFold.Pack.Physical.Setup
open Program PRLogic PRA Scan Assembly Parameter
open Inaccessible Inaccessible.Induction
open Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded
open Dynamic.Session.MinimumBody.Opaque (Codes)
open Dynamic.Session.Seed (routeSchema)
open Uniform (hypotheses width)
open Uniform.Fields (SeedArgs)
open Template (HistoryRow)
open Slot.Launch (Symbols)
open Template.Standard (Admissible)
set_option maxHeartbeats 175000
set_option maxRecDepth 9000
set_option pp.maxSteps 160



open Uniform.Fields
open Inaccessible.Induction.Provenance
open Admission.Verify.Issue.Journal.Return.Blueprint
variable (b : Setup) (seed : Term 2 → Term 2)


open Uniform.Fields.SeedScanner
open Pattern (extend)
variable (E : Engines) (u xs : Term 2)

def engineBack := E.backProposal b.z b.k (b.seedPorts xs) b.readerSend b.readerReply b.orig u (b.scannerProof xs)

def engineFront := E.frontProposal b.z b.k (b.seedPorts xs) u (extend (extend b.rootSlots))
  (b.seedAssumptions b.fixedArgs) (seed xs)

def engineRead (T : Symbols) :=
  HistoryRow (language b.k) hypotheses Uniform.width
    (((b.z.seedFields b.k (b.seedPorts xs) T).launching b.k).tail 0)
    (transcript b.z b.k (E.guardedScan b.k u))

def readEngine {extra : Nat} (space : baseSpace b.k extra ≤ b.reserve)
    (sym : b.scan = E.guardedScan b.k u)
    (back : b.passes (b.engineBack E u xs))
    (front : b.passes (b.engineFront seed E u xs))
    (h : b.engineRead E u xs (b.rootSymbols seed xs)) :
    b.baseChecked xs (b.rootSymbols seed xs) := by
  let T := b.rootSymbols seed xs
  have e : Proof hypotheses (.eq (E.guardedScan b.k u) (RootCode.guardThree T.scan)) := by
    unfold T rootSymbols seedSymbols
    rw [sym]
    exact E.jointChoice b.z b.k (b.seedPorts xs) b.readerSend b.readerReply b.orig u
      (extend (extend b.rootSlots)) (b.seedAssumptions b.fixedArgs) (b.scannerProof xs)
      (seed xs) back front
  exact SeedScanner.entry b.z b.k (b.seedPorts xs) b.readerSend b.readerReply T
    (b.baseFits space xs T).2.1 e h

theorem engineRequests {extra : Nat} (space : baseSpace b.k extra ≤ b.reserve)
    (sym : b.scan = E.guardedScan b.k u)
    (back : b.requests seed (fun ys _ => b.passes (b.engineBack E u ys)))
    (front : b.requests seed (fun ys _ => b.passes (b.engineFront seed E u ys)))
    (h : b.requests seed (b.engineRead E u)) :
    b.requests seed b.baseChecked := by
  intro H V e f g
  obtain ⟨l⟩ := back H V e f g
  obtain ⟨r⟩ := front H V e f g
  obtain ⟨t⟩ := h H V e f g
  exact ⟨b.readEngine seed E u ((b.screened H).selected V) space sym l r t⟩

end TimeTravelZF.Arithmetic.Certificate.MinimumFold.Pack.Physical.Setup
