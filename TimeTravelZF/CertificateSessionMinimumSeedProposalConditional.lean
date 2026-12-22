import TimeTravelZF.CertificateSessionMinimumSeedProposalChecks
import TimeTravelZF.CertificateSessionMinimumContextTableMenuExcludeResult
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

/-- Combine facts available at the physical base with checks that require all
four extra launch assumptions. No weakening of a coded history is used. -/
def compose {t : Slot 2} (q : Program 3) (x : Term n) (A X Y U V W : Formula n) :
    Procedure t []
      (.imp (Slot.launchLaw q x (.imp A (.imp U (.imp X (.imp Y (.imp V (.imp W .falsum)))))))
        (.imp A (.imp (.imp (truthAt x) X) (.imp (.imp (truthAt x) Y)
          (.imp (Slot.launchLaw q x U) (.imp (Slot.launchLaw q x V)
            (.imp (Slot.launchLaw q x W) (Slot.launchLaw q x .falsum)))))))) := by
  let Γ := [remainingThree q x, truthAt x, noSets x, Bridge.source q x,
    Slot.launchLaw q x W, Slot.launchLaw q x V, Slot.launchLaw q x U,
    Formula.imp (truthAt x) Y, Formula.imp (truthAt x) X, A,
    Slot.launchLaw q x (.imp A (.imp U (.imp X (.imp Y (.imp V (.imp W .falsum))))))]
  have rem : Procedure t Γ (remainingThree q x) :=
    .logical (.premise (.zero))
  have trueAt : Procedure t Γ (truthAt x) :=
    .logical (.premise (.succ (.zero)))
  have ns : Procedure t Γ (noSets x) :=
    .logical (.premise (.succ (.succ (.zero))))
  have src : Procedure t Γ (Bridge.source q x) :=
    .logical (.premise (.succ (.succ (.succ (.zero)))))
  have last : Procedure t Γ (Slot.launchLaw q x W) :=
    .logical (.premise (.succ (.succ (.succ (.succ (.zero))))))
  have first : Procedure t Γ (Slot.launchLaw q x V) :=
    .logical (.premise (.succ (.succ (.succ (.succ (.succ (.zero)))))))
  have path : Procedure t Γ (Slot.launchLaw q x U) :=
    .logical (.premise (.succ (.succ (.succ (.succ (.succ (.succ (.zero))))))))
  have leaves : Procedure t Γ (Formula.imp (truthAt x) Y) :=
    .logical (.premise (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.zero)))))))))
  have nums : Procedure t Γ (Formula.imp (truthAt x) X) :=
    .logical (.premise (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.zero))))))))))
  have succ : Procedure t Γ (A) :=
    .logical (.premise (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.zero)))))))))))
  have law : Procedure t Γ (Slot.launchLaw q x (.imp A (.imp U (.imp X (.imp Y (.imp V (.imp W .falsum))))))) :=
    .logical (.premise (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.zero))))))))))))
  have useLaw {B : Formula n} (h : Procedure t Γ (Slot.launchLaw q x B)) : Procedure t Γ B :=
    (((h.impElim src).impElim ns).impElim trueAt).impElim rem
  have p := ((useLaw law).impElim succ).impElim (useLaw path)
  have r := (p.impElim (nums.impElim trueAt)).impElim (leaves.impElim trueAt)
  have stop := (r.impElim (useLaw first)).impElim (useLaw last)
  exact .impIntro (.impIntro (.impIntro (.impIntro (.impIntro (.impIntro
    (.impIntro (.impIntro (.impIntro (.impIntro (.impIntro stop))))))))))

def exportRow {A : Formula 31} (r : InScope F σ w G L fit A) :
    AtBase F σ w G L (Slot.launchLaw (scannerAt fit) (.var 0) A) :=
  MountedMenu.discharge (MountedMenu.discharge
    (MountedMenu.discharge (MountedMenu.discharge r)))

def mp {A B : Formula 31} (h : Stack F σ w G) (p : AtBase F σ w G L (.imp A B))
    (r : AtBase F σ w G L A) : AtBase F σ w G L B :=
  Batch.apply (A := statement F σ A) (B := statement F σ B) p r (h.frame.form σ A)

structure Pending (F : Term 2 → Slot 2) (σ : Slots 2 31) (w : Term 2) (G : Term 2 → Term 2)
    (L : HistoryInduction.Language) (fit : Space d) where
  paths : InScope F σ w G L fit (outerMiss (inner (leaf d) (choices fit)) (outer fit) (.var 0))
  main : InScope F σ w G L fit (onLayer (leaf d) (choices fit) (leaf d) (.var 0)).neg
  parameters : InScope F σ w G L fit (onLayer (leaf d) (choices fit) (choices fit) (.var 0)).neg

theorem finish (h : Stack F σ w G) (arity : (F .zero).arity = d)
    (c : Facts F σ w G L fit) (p : Pending F σ w G L fit) :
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
  let partialRow := mp h (mp h fixed (exportRow p.paths)) (exportRow p.main)
  exact ⟨mp h partialRow (exportRow p.parameters)⟩

theorem checked (E : Engines) (k : Nat) (u : Term 2)
    (v : Template.Standard.Admissible hypotheses σ w)
    (e : Expressible G) (ctx : ∀ xs, Proof hypotheses (envOk w (G xs)))
    (c : Facts (frameAt E k d u) σ w G L fit)
    (p : Pending (frameAt E k d u) σ w G L fit) :
    Nonempty (Batch L w G (fun _ => goalAt E k u σ)) := by
  obtain ⟨row⟩ := finish (port E k d u v e ctx) rfl c p
  exact ⟨row.cast (fun _ => ForEngine.goal E k u fit σ)⟩

end Joint
end TimeTravelZF.Arithmetic.Certificate.Parameter.ScanTable.LaunchCode
