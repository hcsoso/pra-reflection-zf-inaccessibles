import TimeTravelZF.CertificateSessionMinimumSeedScannerEngineChainBook
import TimeTravelZF.CertificateSessionMinimumSeedProposalOuterApply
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
set_option maxHeartbeats 130000


open Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded
open Template (Row)
open TreeScan Lowering
open Script.Scan (nonzeroTerm liveEq)
open ScannerCode (fixedP)
open Safe (args3 hit apply3)
open Slot (compiled peak)
open ScanTable
namespace Volumes
variable {S : Slot 2} {p q : Program 3} {x y z a g b u v : Term n}
variable {Γ : List (Formula 2)} {W G X Y Z A B C U V : Term 2}
set_option pp.maxSteps 120

open ScanTable.LaunchCode.ForEngine.Outer.Evaluation (Ready)
open ScanTable.LaunchCode.ForEngine.Outer.Evaluation (applyZero)
open SourceProgram.Checked (run runOk)
open RootCut (four)
open Safe (probe probeOk)
open Links (added denied cutRead)
open Carry (read wide number)
def readBook (E : Engines) (k : Nat) (u : Term 2) (env : Proof hypotheses (envOk width G))
    (valid : Proof hypotheses (symbolOk (.numeral 2) u))
    (r : Row hypotheses width G (Carry.read (E.arm k u) (ObjectCode.chain k) (BookCode.start k))) :
    Row hypotheses width G (Carry.read (E.arm k u) (Links.Sweep.leftBook k u) (BookCode.entry k)) := by
  have a := CodeValidity.book (Γ := hypotheses) width
  have b := runOk width (CodeValidity.assemble valid)
  have c := Groups.entryOk k
  exact cutReadAt (X := ObjectCode.chain k) (U := E.arm k u) env (E.armValid k u) a c b (Chains.chainOK k) (readCell E k u valid c env) r

def wideBook (k : Nat) (u : Term 2) (env : Proof hypotheses (envOk width G))
    (valid : Proof hypotheses (symbolOk (.numeral 2) u))
    (fit : Row hypotheses width G (Links.fits BookCode.book (number width)))
    (left : Row hypotheses width G (wide (tree u) (number width)))
    (r : Row hypotheses width G (wide (ObjectCode.chain k) (number width))) :
    Row hypotheses width G (wide (Links.Sweep.leftBook k u) (number width)) := by
  have a := CodeValidity.book (Γ := hypotheses) width
  have b := runOk width (CodeValidity.assemble valid)
  have c := Groups.entryOk k
  have d := numeralOk (Δ := hypotheses) width width
  exact cutWideAt (t := ObjectCode.chain k) env a c b (Chains.chainOK k) d fit left r

structure Input (E : Engines) (k : Nat) (u G : Term 2) where
  book : Row hypotheses width G (Links.fits BookCode.book (number width))
  treeWidth : Row hypotheses width G (wide (tree u) (number width))
  chainWidth : Row hypotheses width G (wide (ObjectCode.chain k) (number width))
  chainRead : Row hypotheses width G (Carry.read (E.arm k u) (ObjectCode.chain k) (BookCode.start k))

def through (E : Engines) (k : Nat) (u : Term 2) (env : Proof hypotheses (envOk width G))
    (src : Row hypotheses width G (Uniform.source k))
    (valid : Proof hypotheses (symbolOk (.numeral 2) u)) (h : Input E k u G) :
    Unary.Continuation E k u G :=
  Links.Trace.through E k u env src valid (Chains.chainOK k) (readBook E k u env valid h.chainRead)
    (wideBook k u env valid h.book h.treeWidth h.chainWidth)

end Volumes
end TimeTravelZF.Arithmetic.Certificate.Uniform.Fields.SeedScanner
