import TimeTravelZF.CertificateSessionMinimumSeedProposalOuterContext
import TimeTravelZF.CertificateSessionMinimumSeedProposalMainProject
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
set_option maxHeartbeats 150000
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


attribute [local irreducible] Arithmetic.Certificate.program
open Template.Standard (Admissible)
variable {g₀ : Term 2}

attribute [local irreducible] TreeScan.scan Reader.scanner

open MinimumFold.Pack.ContextCode (substituted)
open Joint (frameAt scope InScope OuterChecks)
variable (R : Engines) (k : Nat) (u : Term 2) (fit : Space d)
variable {H : Term 2 → Term 2}

def base (cap : required ≤ d) (v : Admissible hypotheses σ w)
    (e : Expressible H) (ctx : ∀ x, Proof hypotheses (envOk w (H x))) :
    Batch L w H (fun _ => (ForEngine.frame R k d (TreeSyntax.guard u)).form σ (statementAt fit)) := by
  let S := ForEngine.frame R k d (TreeSyntax.guard u)
  let r := build (L := L) R k (TreeSyntax.guard u) fit cap v (TreeSyntax.closed u)
    (Positive.context u (.logical (.premise .zero)))
  refine ⟨_,substituted e r.code,fun xs => ?_⟩
  let h : HistoryRow L hypotheses w (H xs) (S.form (direct (σ 0)) (statementAt fit)) :=
    ⟨_,MinimumFold.Pack.ContextCode.specialize (ctx xs) r⟩
  exact (h.cast (Uniform.Fields.sameForm S _ _ (MinimumFold.Pack.ContextCode.aligned v)
    (statementAt fit))).check

def inside (h : Stack F σ w G) (Δ : List (Formula 31)) :
    Stack F σ w (stack F σ G Δ) where
  frame := h.frame
  expr := MinimumFold.Pack.Expressible.stack σ Δ h.frame h.expr
  good := h.good
  valid := h.valid
  ctx := fun xs =>
    let T := F xs
    let ok := h.good xs
    (T.scope ok).env (m := 31) (e := (show T.language.E 31 from σ))
      (w := w) (show (T.scope ok).Valid (m := 31) σ w from h.valid) (h.ctx xs) Δ

local notation "guardedU" => TreeSyntax.guard u
local notation "port" => frameAt R k d (TreeSyntax.guard u)

theorem main (cap : required ≤ d) (h : Stack port σ w G) :
    Nonempty (InScope port σ w G L fit
      (onLayer (leaf d) (choices fit) (leaf d) (.var 0)).neg) := by
  let st := inside h (scope fit)
  let src := Bridge.source (scannerAt fit) (.var (n := 31) 0)
  obtain ⟨p⟩ := h.compile (L := L) (Δ := scope fit) (A := src)
    (fun _ _ => .logical (.premise (.succ (.succ (.succ .zero)))))
  let c := base (L := L) R k u fit cap st.valid st.expr st.ctx
  exact ⟨Batch.apply (A := statement port σ src) (B := statement port σ
    (onLayer (leaf d) (choices fit) (leaf d) (.var 0)).neg) c p (h.frame.form σ src)⟩

theorem finish (cap : required ≤ d) (h : Stack port σ w G)
    (casesAt : ∀ g : Term 3, (∀ t, g.subst (MinimumFold.Pack.bind t) = stack port σ G (scope fit) t) →
      Nonempty (Distinct R k guardedU fit σ w g L)) :
    Nonempty (OuterChecks port σ w G L fit) := by
  let st := inside h (scope fit)
  obtain ⟨g,hg⟩ := st.expr
  obtain ⟨paths⟩ := casesAt g hg
  obtain ⟨closed⟩ := main (L := L) R k u fit cap h
  exact ⟨exclude R k guardedU fit σ g h.valid hg st.ctx paths,closed⟩

end ForEngine.Outer.Main
end TimeTravelZF.Arithmetic.Certificate.Parameter.ScanTable.LaunchCode
