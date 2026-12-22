import TimeTravelZF.CertificateSessionMinimumSeedProposalStock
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

open Template (Row)
theorem liftSmall (a : Term 2) (p : Term n) :
    (lift a).subst (Input.large p) = a.subst (Input.small p) := by
  rw [lift,Specialize.termComp]
  apply congrArg (fun f => a.subst f)
  funext i
  refine Fin.cases ?_ (Fin.cases ?_ (fun j => Fin.elim0 j)) i <;> rfl

variable {g : Term 3}

def entry (T : Slot 2) (σ : Slots 2 31) (p : Term n) (a : Formula 31) :=
  (T.form σ a).subst (Input.small p)

theorem split (p : Term n) (l r : List (Formula 31)) :
    (context T σ g (l ++ A :: r)).subst (Input.large p) =
      prepend (l.map (entry T σ p)) (cons (entry T σ p A)
        ((context T σ g r).subst (Input.large p))) := by
  induction l with
  | nil =>
    simp only [List.nil_append,context,cons,Term.subst_binary,liftSmall]
    rfl
  | cons a l ih =>
    simp only [List.cons_append,context,cons,Term.subst_binary,liftSmall] at ih ⊢
    rw [ih]
    rfl

theorem access (p : Term n) (mem : A ∈ Ξ)
    (ctx : Proof Δ (envOk (w.subst (Input.small p))
      ((context T σ g Ξ).subst (Input.large p))))
    (src : Proof Δ (MinimumFold.Pack.ContextCode.source.subst (Input.small p)))
    (ok : Proof hypotheses (well w (T.form σ A))) :
    Nonempty (HistoryRow L Δ (w.subst (Input.small p))
      ((context T σ g Ξ).subst (Input.large p)) (entry T σ p A)) := by
  obtain ⟨l,r,rfl⟩ := List.mem_iff_append.mp mem
  rw [split p l r] at ctx ⊢
  have h : Proof Δ (well (w.subst (Input.small p)) (entry T σ p A)) := by
    have k := Input.project ok p src
    simp only [well,Formula.subst,Term.subst_binary,Term.subst_one] at k
    exact k
  exact ⟨Row.history ⟨_,underPrefix _ ctx h⟩ L⟩

end Stock
end Joint
end TimeTravelZF.Arithmetic.Certificate.Parameter.ScanTable.LaunchCode
