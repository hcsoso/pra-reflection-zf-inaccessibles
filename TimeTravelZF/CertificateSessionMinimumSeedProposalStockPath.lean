import TimeTravelZF.CertificateSessionMinimumSeedProposalStockAccess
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

theorem assemble (h : Stack F σ w G) (arity : (F .zero).arity = d)
    (c : Facts F σ w G L fit) (path : AtBase F σ w G L (Slot.launchLaw (scannerAt fit) (.var 0) (ForEngine.Outer.goal fit)))
    (main : InScope F σ w G L fit (onLayer (leaf d) (choices fit) (leaf d) (.var 0)).neg)
    (base : AtBase F σ w G L (scopedLayer fit (.var 0))) :
    Nonempty (AtBase F σ w G L (Slot.launchLaw (scannerAt fit) (.var 0) .falsum)) := by
  have space : ∀ T : Slot 2, T.arity = (F .zero).arity → Slot.VariableRoom 29 T :=
    fun T eq => (Slot.variableCapacity 29).fits T
      (by rw [eq,arity]; exact (Nat.max_le.mp fit.fits).2)
  obtain ⟨r⟩ := h.compile (L := L) (Δ := scope fit)
    (A := eliminate (leaf d) (choices fit) (outer fit) (.var 0))
    (fun T e => scopeRule (space T e) _ _ _ _)
  let q := scannerAt fit
  let x := Term.var (n := 31) 0
  obtain ⟨law⟩ := h.compile (L := L) (Δ := []) (fun T _ => compose (t := T) q x
    (Slot.noSucc q x) (numbers q x) (leavesAt x)
    (outerMiss (inner (leaf d) (choices fit)) (outer fit) x)
    (onLayer (leaf d) (choices fit) (leaf d) x).neg
    (onLayer (leaf d) (choices fit) (choices fit) x).neg)
  let beginRow := mp h (mp h law (exportRow (fit := fit) r)) c.successor
  let fixed := mp h (mp h beginRow c.numbers) c.leaves
  let partialRow := mp h (mp h fixed path) (exportRow main)
  exact ⟨mp h partialRow base⟩


def fixed (fit : Space d) : List (Formula 31) :=
  [Slot.noSucc (scannerAt fit) (.var 0),.imp (truthAt (.var 0)) (numbers (scannerAt fit) (.var 0)),
    .imp (truthAt (.var 0)) (leavesAt (.var 0))]

theorem addFixed (c : Facts F σ w G L fit) (e : Available F σ w G L Ξ) :
    Available F σ w G L (fixed fit ++ Ξ) := by
  intro a ha
  simp only [fixed,List.cons_append,List.nil_append,List.mem_cons] at ha
  rcases ha with rfl|rfl|rfl|tail
  · exact ⟨c.successor⟩
  · exact ⟨c.numbers⟩
  · exact ⟨c.leaves⟩
  · exact e a tail

variable (E : Engines) (k : Nat) (u : Term 2) (fit : Space d)
local notation "portF" => frameAt E k d u
def Coverage (Ξ : List (Formula 31)) (L : HistoryInduction.Language) :=
  ∀ {σ : Slots 2 31} {w : Term 2}, Template.Standard.Admissible hypotheses σ w →
    ∀ g : Term 3, Nonempty (Distinct E k u fit σ w
      (context (ForEngine.frame E k d u) σ g (scope fit ++ (fixed fit ++ Ξ))) L)

theorem path (h : Stack portF σ w G)
    (c : Facts portF σ w G L fit) (e : Available portF σ w G L Ξ)
    (proof : Coverage E k u fit Ξ L) :
    Nonempty (AtBase portF σ w G L
      (Slot.launchLaw (scannerAt fit) (.var 0) (ForEngine.Outer.goal fit))) := by
  obtain ⟨g,hg⟩ := h.expr
  obtain ⟨paths⟩ := proof h.valid g
  let t := Main.inside h (fixed fit ++ Ξ)
  let st := Main.inside t (scope fit)
  let ctx := context (ForEngine.frame E k d u) σ g (scope fit ++ (fixed fit ++ Ξ))
  let a : InScope portF σ w (stack portF σ G (fixed fit ++ Ξ)) L fit (ForEngine.Outer.goal fit) :=
    ForEngine.Outer.exclude E k u fit σ ctx h.valid (combined (T := ForEngine.frame E k d u) (σ := σ) (Ξ := fixed fit ++ Ξ) hg (scope fit)) st.ctx paths
  exact consume h (addFixed c e) (exportRow a)

end Stock
end Joint
end TimeTravelZF.Arithmetic.Certificate.Parameter.ScanTable.LaunchCode
