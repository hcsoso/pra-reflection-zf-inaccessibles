import TimeTravelZF.CertificateSessionMinimumSeedProposalMainParse
set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Parameter.ScanTable.LaunchCode
open Program PRLogic PRA Scan Assembly
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open Inaccessible.Induction.Transfer
open TreeScan
open Slot (compiled peak)
open ScannerCode (fixedP)
variable {n : Nat} {Δ : List (Formula n)} {S : Slot n}
variable {x y z : Term n} {p q r : Program 3}
set_option maxHeartbeats 48000
set_option maxRecDepth 6000
set_option pp.maxSteps 180

open FixedLookup
open FixedLookup.NumberGate.LiteralPass (remainingThree)
open FixedLookup.NumberGate (truthAt)
open Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded
open Dynamic.Session.Prune (peel)
open FixedBook (full)
open Slot (registerNode registerContext)


open Dynamic.Session.PhysicalLaunch
open ProofPort (Stack statement stack)
open NumberSite.DynamicSite.Callback.MountedMenu (useBatch)
open MinimumFold.Pack (Expressible Frame)
open MinimumFold.Pack.ContextCode (Batch)
open Pattern (Slots)
open Uniform (hypotheses)
open Uniform.Fields.SeedScanner (Engines)
variable {F : Term 2 → Slot 2} {G : Term 2 → Term 2} {w : Term 2} {σ : Slots 2 31}
variable {L : HistoryInduction.Language} {d : Nat}



namespace ForEngine.Outer.Main
open Script.Scan
open Dynamic.Session
open TreeScan.Library
variable {t : Slot 2}

open Lowering
open Uniform.Fields.SeedScanner
open Template (Row HistoryRow)
open ClaimCode.Path.ArithmeticRead (direct directValid)
open ClaimCode.Path (fromEnv)
variable {g f l a b c : Term n}

open Template (pairMove)
open Safe (apply3)
open TreeScan.Travel.Inputs
open SourceProgram.Checked.AllowanceRead (target)
variable {Γ : List (Formula 2)} {A B C D E W U V : Term 2}

def constCode (e : Term n) := PathCode.binary e (fixedP (.zero 3)) (fixedP (.zero 3))

def bodyCode (x y : Term n) :=
  let zero := fixedP (.zero 3)
  let one := fixedP (constNat 3 1)
  let ctx := fixedP TreeScan.contextP
  let op := ScannerCode.node one (ScannerCode.node x zero)
  PathCode.guard 3 (fixedP TreeScan.current)
    (ScannerCode.node (ScannerCode.pair one (ScannerCode.pair op ctx)) (ScannerCode.pair y zero))
    (PathCode.binary (fixedP contextMember) ctx x)

structure Room (S : Slot 2) : Prop where
  small : Plain S
  member : peak contextMember < S.arity
  context : peak contextP < S.arity
  node : peak .nodeCode < S.arity
  pair : peak .pairCode < S.arity
  enough : width ≤ S.arity
  parsedFits : Slot.formulaPeak (parsed (.var (n := 6) 0) (.var 3) (.var 4) (.var 5)) < S.arity
  ctxFits : Slot.termPeak (TreeScan.ctx (.var (n := 6) 0)) < S.arity

def capacityFor : Capacity Room := by
  let s := max capacity.width (max (peak contextMember + 1) (max (peak contextP + 1)
    (max (peak .nodeCode + 1) (max (peak .pairCode + 1) (max width
      (max (Slot.formulaPeak (parsed (.var (n := 6) 0) (.var 3) (.var 4) (.var 5)) + 1)
        (Slot.termPeak (TreeScan.ctx (.var (n := 6) 0)) + 1)))))))
  refine ⟨s,fun S h => ?_⟩
  simp only [s,Nat.max_le] at h
  obtain ⟨plain,a,b,c,d,e,f,g⟩ := h
  exact ⟨capacity.fits S plain,a,b,c,d,e,f,g⟩


end ForEngine.Outer.Main
end TimeTravelZF.Arithmetic.Certificate.Parameter.ScanTable.LaunchCode
