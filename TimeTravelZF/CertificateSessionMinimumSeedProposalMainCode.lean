import TimeTravelZF.CertificateSessionMinimumSeedProposalMainBudget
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

def compiledMachine (r : Room t) (a : t.compiled Γ A p) (b : t.compiled Γ B q) :
    t.compiled Γ (bodyCode A B) (machine p q) := by
  have gt := r.small.scan.wide
  have z := Slot.compiled.fixed (slot := t) (Δ := Γ) (.zero 3) (Nat.lt_trans (by decide : 0 < 3) gt)
  have o := Slot.compiled.fixed (slot := t) (Δ := Γ) _ r.small.top
  have v := Slot.compiled.fixed (slot := t) (Δ := Γ) _ r.context
  have node := Slot.compiled.fixed (slot := t) (Δ := Γ) .nodeCode r.node
  have pair := Slot.compiled.fixed (slot := t) (Δ := Γ) .pairCode r.pair
  have mem := Slot.compiled.fixed (slot := t) (Δ := Γ) contextMember r.member
  have i := Slot.compiled.fixed (slot := t) (Δ := Γ) current (Nat.lt_trans (by decide : 0 < 3) gt)
  have op := Slot.compiled.two gt node o (.two gt node a z)
  have cell := Slot.compiled.two gt node (.two gt pair o (.two gt pair op v)) (.two gt pair b z)
  have h := LaunchCode.guard r.small i cell (.two gt mem v a)
  exact h

def virtual (x y : Term 2) : Slot 2 :=
  ⟨capacityFor.width,fun | 0 => x | _+1 => y,fun _ => .zero⟩

def six (a b c g f l : Term n) : Fin 6 → Term n :=
  Fin.cases a (Fin.cases b (Fin.cases c (Fin.cases g (Fin.cases f (Fin.cases l Fin.elim0)))))

def triple := Safe.args3 (.var (n := 6) 0) (.var 1) (.var 2)

def applied (a : t.compiled Γ A p) (σ : Fin 6 → Term 2) :
    Proof Γ (.eq (apply3 A (σ 0) (σ 1) (σ 2)) (t.expr σ (.app p triple))) :=
  Slot.compiled.application (σ := σ) (v := triple) a (fun i =>
    Fin.cases (.refl _) (Fin.cases (.refl _) (Fin.cases (.refl _) (fun j => Fin.elim0 j))) i)

def reading (e : Term 2) (σ : Fin 6 → Term 2) :=
  Assembly.conj (equals (Pattern.expr σ (TreeScan.ctx (.var 0))) (σ 3))
    (Safe.hit e (σ 0) (σ 1) (σ 2))

def output (σ : Fin 6 → Term 2) :=
  Pattern.form (direct σ) (parsed (.var 0) (.var 3) (.var 4) (.var 5))


end ForEngine.Outer.Main
end TimeTravelZF.Arithmetic.Certificate.Parameter.ScanTable.LaunchCode
