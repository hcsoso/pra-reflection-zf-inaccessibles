import TimeTravelZF.CertificateSessionMinimumSeedProposalMainAlign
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


variable {g₀ : Term 2}
def interpret (a : Proof Γ (TreeSyntax.ok A)) (b : Proof Γ (TreeSyntax.ok B))
    (h : Evaluation.Ready Γ W g₀ C D E) (v : Proof Γ (expression W U)) :
    let σ := six C D E U (target (Evaluation.raw A)) (Positive.literal B)
    HistoryRow L Γ W g₀ (arrow (reading (ScannerCode.closed A B) σ) (output σ)) := by
  let σ := six C D E U (target (Evaluation.raw A)) (Positive.literal B)
  have sa := TreeSyntax.recognized a
  have sb := TreeSyntax.recognized b
  have z := fixedSymbol (Δ := Γ) (.zero 3)
  have x := SeedSymbols.callTwo sa z z
  have y := SeedSymbols.start sb
  let S := virtual (constCode A) (PathCode.start B)
  have R : Room S := capacityFor.fits _ (Nat.le_refl _)
  have ok : S.Good Γ := fun | 0 => x | _+1 => y
  let i : Fin S.arity := ⟨0,Nat.lt_trans (by decide : 0 < 3) R.small.scan.wide⟩
  have left : S.compiled Γ (constCode A) (Slot.marker S.arity) := mainCode S
  have right : S.compiled Γ (PathCode.start B) (S.auxiliary i) := auxCode S i
  have valid : ∀ j, Proof Γ (expression W (σ j)) :=
    Fin.cases h.node (Fin.cases h.left (Fin.cases h.right (Fin.cases v
      (Fin.cases (numeralOk _ _) (Fin.cases (numeralOk _ _) (fun j => Fin.elim0 j))))))

  let p := parse R.small.scan.wide R.enough (Slot.marker S.arity) (S.auxiliary i)
    triple (.var 3) (.var 4) (.var 5)
  have out := (p.run ok (directValid valid) (fromEnv h.ctx)).cast (align R left right σ).symmEq
  have k : Quote.Link Γ W g₀ _ _ :=
    ⟨Evaluation.applied h x,SourceProgram.Checked.runOk _ sa,Evaluation.applyZero h sa⟩
  have l : Quote.Link Γ W g₀ _ _ := ⟨k.right,numeralOk _ _,Verify.apply h.ctx a⟩
  have j := Evaluation.startAt h sb (Verify.apply h.ctx b)
  exact ((out.history L).apply ((Quote.chain h.ctx k l).row.history L)).apply (j.history L)

end ForEngine.Outer.Main
end TimeTravelZF.Arithmetic.Certificate.Parameter.ScanTable.LaunchCode
