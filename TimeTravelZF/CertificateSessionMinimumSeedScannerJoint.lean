import TimeTravelZF.CertificateSessionMinimumSeedScannerGuard
import TimeTravelZF.CertificateSessionMinimumLockSimple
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


def pass {L : HistoryInduction.Language} (p : Proposal L n)
    (h : Proof Δ (.eq p.observed p.expected)) : Proof Δ (.eq p.test .one) :=
  (TreeScan.Travel.Inputs.Test.equality
    (Fin.cases p.observed (Fin.cases p.expected Fin.elim0) : Fin 2 → Term n) (.var 0) (.var 1)).give h

variable (z : Fields) (k : Nat) (P : Slot.Ports) (rest fallback : Program 3)
  (orig : Term 29) (u : Term 2) (τ : Slots 2 31) (Λ : List (Formula 31)) (r s : Term 2)

def backProposal := z.sample k P rest fallback orig (guardedScan k u) r
def frontProposal := LaunchLog.seedCheck (Reader.fields z k P) k (Reader.frame k P)
  τ Λ (symbols (guardedScan k u)) (combined 29) s

def choice := proposalSymbols k P z rest fallback orig (guardedScan k u)
  (originalCode k P z (guardedScan k u) τ Λ r s)

def jointChoice
    (back : let p := backProposal z k P rest fallback orig u r
            Proof hypotheses (.eq p.observed p.expected))
    (front : let p := frontProposal z k P u τ Λ s
             Proof hypotheses (.eq p.observed p.expected)) :
    Proof hypotheses (.eq (guardedScan k u)
      (RootCode.guardThree (choice z k P rest fallback orig u τ Λ r s).scan)) := by
  let c := guardedScan k u
  let a := originalCode k P z c τ Λ r s
  let p := z.sample k P rest fallback orig c a
  have eq : Proof hypotheses (.eq a r) :=
    RootCode.yes _ _ (pass (frontProposal z k P u τ Λ s) front)
  have e : Proof hypotheses (.eq p.observed p.expected) :=
    (mapOne (course (Scan.step (rules (language k)).scanner)) eq).eqTrans back
  have same := LaunchLog.scanChoice (symbols c) (combined 29) (pass p e)
  have ok := scanPass (Γ := hypotheses) k u
  exact ok.symmEq.eqTrans (Slot.PortAgreement.protect (ok.symmEq.eqTrans same))

end TimeTravelZF.Arithmetic.Certificate.Uniform.Fields.SeedScanner
