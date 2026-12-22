import TimeTravelZF.CertificateSessionMinimumSeedScannerJoint
import TimeTravelZF.CertificateSessionMinimumSeedLaunchBaseReduction
set_option autoImplicit false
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
variable (u xs : Term 2)

def before := backProposal b.z b.k (b.seedPorts xs) b.readerSend b.readerReply b.orig u (b.scannerProof xs)

def afterCheck := frontProposal b.z b.k (b.seedPorts xs) u (extend (extend b.rootSlots))
  (b.seedAssumptions b.fixedArgs) (seed xs)

def passes (p : Proposal (language b.k) 2) :=
  Proof hypotheses (.eq p.observed p.expected)

def scanned (T : Symbols) :=
  HistoryRow (language b.k) hypotheses Uniform.width
    (((b.z.seedFields b.k (b.seedPorts xs) T).launching b.k).tail 0)
    (transcript b.z b.k (guardedScan b.k u))

def readRoot {extra : Nat} (space : baseSpace b.k extra ≤ b.reserve)
    (sym : b.scan = guardedScan b.k u)
    (back : b.passes (b.before u xs))
    (front : b.passes (b.afterCheck seed u xs))
    (h : b.scanned u xs (b.rootSymbols seed xs)) :
    b.baseChecked xs (b.rootSymbols seed xs) := by
  let T := b.rootSymbols seed xs
  have e : Proof hypotheses (.eq (guardedScan b.k u) (RootCode.guardThree T.scan)) := by
    unfold T rootSymbols seedSymbols
    rw [sym]
    exact jointChoice b.z b.k (b.seedPorts xs) b.readerSend b.readerReply b.orig u
      (extend (extend b.rootSlots)) (b.seedAssumptions b.fixedArgs) (b.scannerProof xs)
      (seed xs) back front
  exact SeedScanner.entry b.z b.k (b.seedPorts xs) b.readerSend b.readerReply T
    (b.baseFits space xs T).2.1 e h

theorem scannerRequests {extra : Nat} (space : baseSpace b.k extra ≤ b.reserve)
    (sym : b.scan = guardedScan b.k u)
    (back : b.requests seed (fun ys _ => b.passes (b.before u ys)))
    (front : b.requests seed (fun ys _ => b.passes (b.afterCheck seed u ys)))
    (h : b.requests seed (b.scanned u)) :
    b.requests seed b.baseChecked := by
  intro H V e f g
  obtain ⟨l⟩ := back H V e f g
  obtain ⟨r⟩ := front H V e f g
  obtain ⟨t⟩ := h H V e f g
  exact ⟨b.readRoot seed u ((b.screened H).selected V) space sym l r t⟩

end TimeTravelZF.Arithmetic.Certificate.MinimumFold.Pack.Physical.Setup
