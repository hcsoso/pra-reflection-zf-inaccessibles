import TimeTravelZF.CertificateSessionMinimumSeedProposalScope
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
set_option maxHeartbeats 80000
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


namespace Joint
open MinimumFold.Pack
open Slot.Launch (combined symbols)
variable (E : Engines) (k d : Nat) (u : Term 2)

theorem constant (T : Slot 2) : Frame (fun _ => T) := by
  refine ⟨⟨T.arity,fun i => lift (T.symbols i),fun i => lift (T.unarySymbols i)⟩,fun xs => ?_⟩
  cases T
  simp only [PathFold.Packed.Rename.slot,liftEq]

def frameAt := fun _ : Term 2 => ForEngine.frame E k d u
def port (v : Template.Standard.Admissible hypotheses σ w)
    (e : Expressible G) (ctx : ∀ xs, Proof hypotheses (envOk w (G xs))) :
    Stack (frameAt E k d u) σ w G :=
  ⟨constant _, e, fun _ => ForEngine.good E k d u, v, ctx⟩

variable {d}
def goalAt (σ : Slots 2 31) := (symbols (E.guardedScan k u)).statement (combined 29) σ

theorem close (fit : Space d) (v : Template.Standard.Admissible hypotheses σ w)
    (e : Expressible G) (ctx : ∀ xs, Proof hypotheses (envOk w (G xs)))
    (c : Cases (frameAt E k d u) σ w G L fit) :
    Nonempty (Batch L w G (fun _ => goalAt E k u σ)) := by
  obtain ⟨row⟩ := run (port E k d u v e ctx) rfl c
  exact ⟨row.cast (fun _ => ForEngine.goal E k u fit σ)⟩

end Joint
end TimeTravelZF.Arithmetic.Certificate.Parameter.ScanTable.LaunchCode
