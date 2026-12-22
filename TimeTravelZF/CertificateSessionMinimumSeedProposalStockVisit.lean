import TimeTravelZF.CertificateSessionMinimumSeedProposalOuterVisit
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
set_option maxHeartbeats 600000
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
open NumberSite.DynamicSite.Callback
open MountedMenu.Exclude (Facts AtBase)
variable {fit : Space d}


open MinimumFold.Pack
open ForEngine.Outer
open Template (HistoryRow)
namespace Stock
attribute [local irreducible] Arithmetic.Certificate.program
variable {T : Slot 2} {A : Formula 31} {Ξ : List (Formula 31)}

open MountedMenu.Root (scopedLayer)
open ForEngine (frame)

open PathFold.Packed
open MinimumFold.Pack.ContextCode.Loop (X I)
open Template.Standard (Admissible)
variable (E : Engines) (k : Nat) (u : Term 2) (fit : Space d)
variable (σ : Slots 2 31) (w : Term 2) (g : Term 3) (Ξ : List (Formula 31))

open TreeSyntax (treeAt)
def Visit (P : Program 2) (z : Term 2) (L : HistoryInduction.Language) :=
  ∀ {σ : Slots 2 31} {w : Term 2} (g : Term 3), Admissible hypotheses σ w →
    Rows E k (TreeSyntax.guard u) fit σ w g Ξ L →
    let B := (input E k (TreeSyntax.guard u) fit σ w g Ξ).plan
    ∀ y, Proof B.ambient (Lookup.occurs (Route.paths (treeAt u)) (treeAt u) y) →
      Proof B.ambient (.eq (.binary P z y) .one) →
      Nonempty (HistoryRow L B.ambient (B.loop.size X) (B.loop.env X) (B.missAt y))

theorem cover (P : Program 2) (z : Term 2)
    (closed : ∀ {Γ : List (Formula 2)}, Proof Γ (MinimumFold.Pack.ContextCode.source.subst (Input.small X)) →
      Proof Γ (Route.holds P z (treeAt u)))
    (deny : Visit E k u fit Ξ P z L) : Coverage E k (TreeSyntax.guard u) fit Ξ L := by
  apply through
  intro τ v q a r
  let g₀ := context (ForEngine.frame E k d (TreeSyntax.guard u)) τ q (premises fit Ξ)
  let B := TreeSyntax.book E k u fit τ v g₀
  have f : B.Fits := (request E k (TreeSyntax.guard u) fit τ v g₀).make (ready E k (TreeSyntax.guard u) fit τ g₀ a)
  let C := ForEngine.Outer.request E k (TreeSyntax.guard u) fit τ v g₀
  have need : Proof B.ambient (C.plan.loop.needs X) := .logical (.premise (.succ .zero))
  rw [C.needs X] at need
  refine B.visit f (TreeSyntax.source B f u (TreeSyntax.rootEq E k u fit τ g₀)) P z (closed need.conjLeft) ?_
    (deny q a r)
  unfold B
  rw [TreeSyntax.pathsEq]
  exact Evaluation.pathsEq _

end Stock
end Joint
end TimeTravelZF.Arithmetic.Certificate.Parameter.ScanTable.LaunchCode
