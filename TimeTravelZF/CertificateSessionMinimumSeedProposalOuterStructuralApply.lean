import TimeTravelZF.CertificateSessionMinimumSeedProposalOuterStructuralFrame
import TimeTravelZF.CertificateSessionMinimumSeedProposalMainBatch
import TimeTravelZF.CertificateSessionMinimumSeedProposalStockAccess
import TimeTravelZF.CertificateSessionMinimumSeedScannerEither
import TimeTravelZF.CertificateSessionMinimumSeedSwitchLoop
import TimeTravelZF.CertificateSessionMinimumSeedScannerGenerator
set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Parameter.ScanTable.LaunchCode.ForEngine.Outer
open Program PRLogic PRA Scan Assembly
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open TreeScan
open TreeScan.Travel.Agreement hiding project
open Uniform.Fields.SeedScanner
open ClaimCode.Path.ArithmeticRead (direct directValid)
open ClaimCode.Path (fromEnv)
open Template (Row HistoryRow)
open Template.Standard (Admissible)
open Pattern (Slots)
open MinimumFold.Pack (Expressible)
open MinimumFold.Pack.ContextCode
open Uniform (hypotheses)
variable {n m d : Nat} {Δ : List (Formula n)} {Γ : List (Formula 2)}
variable {w g a b c x y z : Term 2} {L : HistoryInduction.Language}
set_option maxHeartbeats 450000
set_option maxRecDepth 7500
set_option pp.maxSteps 130
open TreeScan.Travel (size cat catNil)
open CompileTerm.Checked.Cursor (post state subState preNil atTail atHead splitPost atEnd)
variable {i t : Term n}
open TreeScan.Travel.Inputs.Test (termEq)
open Inaccessible.Deduction.Permanent.Merge.Reserve.History (numberSubst)
variable {e p q r u v : Term n}
open TreeScan.Travel (fst snd pair)
open MinimumFold.Pack (bind)
open PathFold.Packed
open Loop (X I)
open TreeScan.Travel.Inputs
open TreeScan.Travel (Law catCons)
open Scan.MP
open Stopping
open Uniform.Fields.SeedScanner.Quote (Link)
open SourceProgram.Checked.AllowanceRead (target)
open Safe (apply3)

namespace Structural
open FixedLookup
open FixedLookup.NumberGate.LiteralPass (remainingThree)
open Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded
open Dynamic.Session
open Dynamic.Session.Prune (branch)
open FixedBook (full)
open Slot (registerNode registerContext)
open Inaccessible.Induction.Transfer.Index (legacy)
open Script.Scan (nonzeroTerm)
open TreeScan (ctx argument)
variable {x y z l r a b u g : Term n} {S : Slot 2}
attribute [local irreducible] Arithmetic.Certificate.program
attribute [local irreducible] TreeScan.scan
set_option maxHeartbeats 250000

open Joint.Stock (entry)
variable {W G U V X B : Term 2} {σ : Slots 2 31}
variable (E : Engines) (m₀ : Nat) (u : Term 2) (fit : Space d)
local notation "T" => ForEngine.frame E m₀ d (TreeSyntax.guard u)
def rejectAt (k : Kind) (p : Term 2) (cap : required ≤ d) (v : Admissible hypotheses σ W)
    (src : Proof Γ (MinimumFold.Pack.ContextCode.source.subst (Input.small p)))
    (env : Proof Γ (envOk (W.subst (Input.small p)) G))
    (launch : HistoryRow L Γ (W.subst (Input.small p)) G
      (entry T σ p (Bridge.source (scannerAt fit) (.var 0))))
    (more : HistoryRow L Γ (W.subst (Input.small p)) G
      (entry T σ p (remainingThree (scannerAt fit) (.var 0))))
    (h : Proof Γ (k.accepts X))
    (left : Proof Γ (edge k.needL (addressAt u p) (TreeScan.lhs X)))
    (right : Proof Γ (edge k.needR (addressAt u p) (TreeScan.rhs X))) :
    HistoryRow L Γ (W.subst (Input.small p)) G
      (Assembly.neg (equals (((T).expr (σ 0) (registerNode (.var 0))).subst (Input.small p))
        (target X))) := by
  let S := Rename.slot (Input.small p) T
  have ok := projected (Γ := Γ) E m₀ u p (d := d)
  have room := ((Slot.variableCapacity 29).fits S (Nat.max_le.mp fit.fits).2).lookup.book.room.scan
  have r := Input.project (v.valid 0 0) p src
  simp only [expression,Formula.subst,Term.subst_binary,Term.subst_one] at r
  have t := tableAt (Γ := Γ) E m₀ u fit p
  let a := active (L := L) room ok (validity u p) t env (valid X r) (leaf d) (choices fit)
    2 (X := TreeScan.lhs X) rfl k.needL left
  let b := active (L := L) room ok (validity u p) t env (valid X r) (leaf d) (choices fit)
    3 (X := TreeScan.rhs X) rfl k.needR right
  rw [scopeSource _ _ _ _ X] at launch
  rw [scopeRemaining _ _ _ _ X] at more
  rw [scopeNode _ _ _ X]
  exact derive (q := scannerAt fit) k (sufficient k cap) room ok env r launch more h a b
end Structural
end TimeTravelZF.Arithmetic.Certificate.Parameter.ScanTable.LaunchCode.ForEngine.Outer