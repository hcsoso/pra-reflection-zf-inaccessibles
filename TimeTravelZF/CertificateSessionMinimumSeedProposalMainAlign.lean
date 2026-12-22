import TimeTravelZF.CertificateSessionMinimumSeedProposalMainCode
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

def align (r : Room t) (a : t.compiled Γ A p) (b : t.compiled Γ B q) (σ : Fin 6 → Term 2) :
    Proof Γ (.eq (arrow (equals (apply3 A (σ 0) (σ 1) (σ 2)) (σ 4))
      (arrow (equals (apply3 B (σ 0) (σ 1) (σ 2)) (σ 5))
        (arrow (reading (bodyCode A B) σ) (output σ))))
      (t.form (direct σ) (implication p q triple (.var 3) (.var 4) (.var 5)))) := by
  have one := t.staticTerm (Δ := Γ) σ .one (Nat.lt_of_lt_of_le
    (by decide : Slot.termPeak (.one (n := 6)) < 4) r.small.scan.wide)
  have l := pairMove 1 (applied a σ) (.refl (σ 4))
  have j := pairMove 1 (applied b σ) (.refl (σ 5))
  have ctx := pairMove 1 (t.staticTerm (Δ := Γ) σ _ r.ctxFits) (.refl (σ 3))
  have k := pairMove 1 (applied (compiledMachine r a b) σ) one
  have o := t.staticForm (Δ := Γ) (direct σ) _ r.parsedFits
  have result := pairMove 3 l (pairMove 3 j (pairMove 3 (pairMove 2 ctx k) o))
  exact result

end ForEngine.Outer.Main
end TimeTravelZF.Arithmetic.Certificate.Parameter.ScanTable.LaunchCode
