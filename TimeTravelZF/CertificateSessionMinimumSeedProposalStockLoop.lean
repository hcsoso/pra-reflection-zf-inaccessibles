import TimeTravelZF.CertificateSessionMinimumSeedProposalStockLaunch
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
def premises := scope fit ++ (fixed fit ++ Ξ)
local notation "T₀" => ForEngine.frame E k d u
def input := request E k u fit σ w (context T₀ σ g (premises fit Ξ))
def Rows (L : HistoryInduction.Language) :=
  ∀ A ∈ premises fit Ξ, Nonempty (HistoryRow L (input E k u fit σ w g Ξ).plan.ambient ((input E k u fit σ w g Ξ).plan.loop.size X)
    ((input E k u fit σ w g Ξ).plan.loop.env X) (entry T₀ σ X A))

theorem rows (v : Admissible hypotheses σ w) : Rows E k u fit σ w g Ξ L := by
  intro a ha
  have r : Proof (input E k u fit σ w g Ξ).plan.ambient ((input E k u fit σ w g Ξ).plan.loop.needs X) := .logical (.premise (.succ .zero))
  rw [(input E k u fit σ w g Ξ).needs X] at r
  have h := ForEngine.good (Γ := hypotheses) E k d u
  have ok := ((ForEngine.frame E k d u).scope h).syntaxOk (m := 31) (e := (show (ForEngine.frame E k d u).language.E 31 from σ)) (w := w)
    (show ((ForEngine.frame E k d u).scope h).Valid (m := 31) σ w from v) a
  rw [(input E k u fit σ w g Ξ).sizeAt X,(input E k u fit σ w g Ξ).stackAt X]
  exact access (T := T₀) (σ := σ) (g := g) X ha r.conjRight r.conjLeft ok

theorem through (go : ∀ {σ : Slots 2 31} {w : Term 2} (g : Term 3),
    Admissible hypotheses σ w → Rows E k u fit σ w g Ξ L →
      Nonempty ((input E k u fit σ w g Ξ).plan.Distinct L)) :
    Coverage E k u fit Ξ L := by
  intro τ v a z
  exact go z a (rows E k u fit τ v z Ξ a)

end Stock
end Joint
end TimeTravelZF.Arithmetic.Certificate.Parameter.ScanTable.LaunchCode
