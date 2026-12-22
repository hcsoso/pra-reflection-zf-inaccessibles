import TimeTravelZF.CertificateSessionMinimumSeedProposalIndexedLaunch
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

def Available (F : Term 2 → Slot 2) (σ : Slots 2 31) (w : Term 2)
    (G : Term 2 → Term 2) (L : HistoryInduction.Language) (Ξ : List (Formula 31)) :=
  ∀ A ∈ Ξ, Nonempty (AtBase F σ w G L A)

theorem consume (h : Stack F σ w G) (s : Available F σ w G L Ξ)
    (b : AtBase F σ w (stack F σ G Ξ) L A) : Nonempty (AtBase F σ w G L A) := by
  induction Ξ generalizing A with
  | nil => exact ⟨b⟩
  | cons head tail ih =>
    obtain ⟨f⟩ := ih (fun a ha => s a (List.mem_cons_of_mem head ha))
      (MountedMenu.discharge (Δ := tail) (A := head) (B := A) b)
    obtain ⟨v⟩ := s head (by simp)
    exact ⟨mp h f v⟩

def context (T : Slot 2) (σ : Slots 2 31) (g : Term 3) : List (Formula 31) → Term 3
  | [] => g
  | a :: l => cons (lift (T.form σ a)) (context T σ g l)

variable {g : Term 3}
theorem atBind (hg : ∀ t, g.subst (MinimumFold.Pack.bind t) = G t)
    (l : List (Formula 31)) (t : Term 2) :
    (context T σ g l).subst (MinimumFold.Pack.bind t) = stack (fun _ => T) σ G l t := by
  induction l with
  | nil => exact hg t
  | cons a l ih =>
    change Term.subst _ (.binary _ _ _) = cons (T.form σ a) (stack (fun _ => T) σ G l t)
    rw [Term.subst_binary,liftEq,ih]
    rfl

theorem append (l : List (Formula 31)) (t : Term 2) :
    stack F σ G (l ++ Ξ) t = stack F σ (stack F σ G Ξ) l t := by
  induction l with
  | nil => rfl
  | cons a l ih => exact congrArg (cons ((F t).form σ a)) ih

theorem combined (hg : ∀ t, g.subst (MinimumFold.Pack.bind t) = G t)
    (l : List (Formula 31)) (t : Term 2) :
    (context T σ g (l ++ Ξ)).subst (MinimumFold.Pack.bind t) =
      stack (fun _ => T) σ (stack (fun _ => T) σ G Ξ) l t :=
  (atBind hg _ t).trans (append l t)

end Stock
end Joint
end TimeTravelZF.Arithmetic.Certificate.Parameter.ScanTable.LaunchCode
