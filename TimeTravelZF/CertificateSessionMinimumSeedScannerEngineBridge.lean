import TimeTravelZF.CertificateSessionMinimumSeedScannerEngineScript
import TimeTravelZF.CertificateSessionMinimumSeedScannerEngineJoint
set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Uniform.Fields.SeedScanner
open Program Stopping PRLogic PRA Scan Assembly Parameter
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open Inaccessible.Induction Inaccessible.Induction.Provenance
open Restart.Cutoff.Guarded
open ClaimCode.Path.ArithmeticRead (direct directValid)
open TreeScan.Travel.Agreement
open Script.Scan (nonzeroTerm liveEq)
open Template (Row pairMove)
open Transfer Aux Aux.Replay
open Safe
open ScannerCode (fixedP)
open RootCut (four)
set_option maxRecDepth 9000
set_option maxHeartbeats 300000
set_option pp.maxSteps 120
namespace Unary
variable {Γ : List (Formula 2)} {W G X Y Z U A B C : Term 2}

open SeedInput Initial
def branch (k : Nat) (u : Term 2) :=
  GroupCode.cut k (BookCode.insert k (OpenCode.assemble u) (ObjectCode.chain k))

def changeRead (e : Proof Γ (.eq A B)) (p : Row Γ W G (reads U B C)) : Row Γ W G (reads U A C) :=
  p.cast (pairMove 1 (mapTwo .nodeCode (.refl _) (mapTwo .nodeCode (.refl _)
    (mapTwo .nodeCode (.refl _) (mapTwo .nodeCode e.symmEq (.refl _))))) (.refl _))

def changeWidth (ctx : Proof Γ (envOk W G))
    (a : Proof Γ (expression W A)) (b : Proof Γ (expression W B))
    (e : Proof Γ (.eq A B)) (p : Row Γ W G (widthCode B)) : Row Γ W G (widthCode A) := by
  let r : Row Γ W G (equals B B) := ⟨_,reflRow ctx b⟩
  exact moveWidth ctx a b (r.cast (pairMove 1 e.symmEq (.refl B))) p

variable (E : Engines) (k : Nat) (u : Term 2)

def Continuation (g : Term 2) := Proof hypotheses (expression width (branch k u)) ×
  Row hypotheses width g (compareAt (dataAt k)) ×
  Row hypotheses width g (reads (E.inner k u)
    (TupleCode.resume k (branch k u)) (TupleCode.initial k)) ×
  Row hypotheses width g (arityOne (TupleCode.resume k (branch k u)))

def left (ctx : Proof hypotheses (envOk width G)) (h : Continuation E k u G) :
    Row hypotheses width G (leftReadsUsing E k u) := by
  let x := script k u
  let r := scriptRead k ctx (E.armValid k u) h.2.1 (branch k u) h.1 h.2.2.1
  have hx := Sequence.scriptOk k h.1
  have e : Proof hypotheses (.eq (safe width x) x) := RootCode.yes _ _ hx
  let p := changeRead e r
  exact (congrArg (fun c => Row hypotheses width G (reads (E.inner k u) (safe width x) c))
    (entryEq k u)).mp p

def bound (ctx : Proof hypotheses (envOk width G)) (h : Continuation E k u G) :
    Row hypotheses width G (leftWidth k u) := by
  let x := script k u
  let r := scriptWidth k ctx (branch k u) h.1 h.2.2.2
  have hx := Sequence.scriptOk k h.1
  have e : Proof hypotheses (.eq (safe width x) x) := RootCode.yes _ _ hx
  exact changeWidth ctx (safeOk width x) hx e r

def launch (z : Fields) (P : Slot.Ports) (T : Slot.Launch.Symbols)
    (hz : z.symbol = guardedRoot k u)
    (h : Continuation E k u (((z.seedFields k P T).launching k).tail 0)) :
    Template.HistoryRow (language k) hypotheses width (((z.seedFields k P T).launching k).tail 0)
      (transcript z k (E.guardedScan k u)) :=
  let ctx := ((z.seedFields k P T).launching k).valid 0
  atLaunchUsing E z k u P T hz (left E k u ctx h) (bound E k u ctx h)

end Unary
end TimeTravelZF.Arithmetic.Certificate.Uniform.Fields.SeedScanner
namespace TimeTravelZF.Arithmetic.Certificate.MinimumFold.Pack.Physical.Setup
open PRLogic Uniform.Fields.SeedScanner
def readScript (b : Setup) (E : Engines) (u xs : Term 2) (T : Parameter.Slot.Launch.Symbols)
    (hz : b.z.symbol = guardedRoot b.k u)
    (h : Unary.Continuation E b.k u (((b.z.seedFields b.k (b.seedPorts xs) T).launching b.k).tail 0)) :
    b.engineRead E u xs T :=
  Unary.launch E b.k u b.z (b.seedPorts xs) T hz h
end TimeTravelZF.Arithmetic.Certificate.MinimumFold.Pack.Physical.Setup
