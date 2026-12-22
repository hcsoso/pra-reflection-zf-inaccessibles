import TimeTravelZF.CertificateSessionMinimumSeedProposalOuterStructuralDerive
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
open Template (pairMove)
variable {W G U V X B : Term 2} {σ : Slots 2 31}
def required := max (need .clash) (max (need .keep) (max (need .cut)
  (max (need .unpack) (max (need .split) (max (need .witness) (need .inst))))))
theorem sufficient (k : Kind) (bound : required ≤ d) : need k ≤ d := by
  simp only [required,Nat.max_le] at bound
  rcases bound with ⟨a,b,c,r,s,f,i⟩
  cases k with
  | clash => exact a
  | keep => exact b
  | cut => exact c
  | unpack => exact r
  | split => exact s
  | witness => exact f
  | inst => exact i

def reg (σ : Slots 2 31) (p : Term 2) := (σ 0 0).subst (Input.small p)
theorem scopeSource (S : Slot 2) (σ : Slots 2 31) (p : Term 2) (q : Program 3) (x : Term 2) :
    entry S σ p (Bridge.source q (.var 0)) =
      (Rename.slot (Input.small p) S).form (direct (vector (reg σ p) x))
        (Bridge.source q (.var 0)) := by
  rw [Joint.Stock.entry,Rename.subForm]
  rfl
theorem scopeRemaining (S : Slot 2) (σ : Slots 2 31) (p : Term 2) (q : Program 3) (x : Term 2) :
    entry S σ p (remainingThree q (.var 0)) =
      (Rename.slot (Input.small p) S).form (direct (vector (reg σ p) x))
        (remainingThree q (.var 0)) := by
  rw [Joint.Stock.entry,Rename.subForm]
  rfl
theorem scopeNode (S : Slot 2) (σ : Slots 2 31) (p : Term 2) (x : Term 2) :
    (S.expr (σ 0) (registerNode (.var 0))).subst (Input.small p) =
      (Rename.slot (Input.small p) S).expr (vector (reg σ p) x) (registerNode (.var 0)) := by
  rw [Rename.subExpr]
  rfl

def addressAt (u p : Term 2) := (address (TreeSyntax.guard u)).subst (Input.small p)
def validity (u p : Term 2) : Proof Γ (TreeSyntax.ok (addressAt u p)) := by
  have h := PRA.Specialize.closed (Δ := Γ) (Input.small p) (TreeSyntax.closed (Γ := []) u)
  simp only [TreeSyntax.ok,Verify.Grammar.valid,Formula.subst,Term.subst_binary,Term.subst_one,
    Term.subst_zero] at h
  exact h
theorem subTable (z p : Term 2) :
    (PathCode.table z).subst (Input.small p) = PathCode.table (z.subst (Input.small p)) := by
  simp only [PathCode.table,PathCode.start,PathCode.binary,PathCode.unary,GateCode.app,
    cons,Term.subst_binary,Term.subst_unary,numberSubst]

variable (E : Engines) (m₀ : Nat) (u : Term 2) (fit : Space d)
local notation "T" => ForEngine.frame E m₀ d (TreeSyntax.guard u)
def projected (p : Term 2) : (Rename.slot (Input.small p) T).Good Γ := by
  intro i
  have h := PRA.Specialize.closed (Δ := Γ) (Input.small p) (ForEngine.good (Γ := []) E m₀ d
    (TreeSyntax.guard u) i)
  simp only [symbolOk,Formula.subst,Term.subst_binary,Pattern.substNum,Term.subst_one] at h
  exact h
def tableAt (p : Term 2) :
    (Rename.slot (Input.small p) T).compiled Γ (PathCode.table (addressAt u p)) (outer fit) := by
  rw [addressAt,← subTable]
  exact auxCode (Rename.slot (Input.small p) T) ⟨1,Nat.lt_trans (by decide : 1 < 3) fit.wide⟩
end Structural
end TimeTravelZF.Arithmetic.Certificate.Parameter.ScanTable.LaunchCode.ForEngine.Outer