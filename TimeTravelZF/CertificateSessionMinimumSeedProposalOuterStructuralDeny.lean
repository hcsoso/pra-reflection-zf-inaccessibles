import TimeTravelZF.CertificateSessionMinimumSeedProposalOuterStructuralClash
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

open Lookup (occurs)
open Route (paths)
def transport {t : Term n} (e : Proof Δ (.eq x y)) (h : Proof Δ (occurs (paths t) t x)) :
    Proof Δ (occurs (paths t) t y) :=
  .impIntro ((PRA.under _ h).impElim (Route.transport _ (.refl _)
    (mapTwo .pairCode (PRA.under _ e) (.refl _)) (.logical (.premise .zero))))

def one {j : Nat} (h : j = 1 ∨ j = 3 ∨ j = 6 ∨ j = 8)
    (eq : Proof Δ (.eq x (unaryCell j (argument x) (TreeScan.ctx x) (TreeScan.lhs x))))
    (v : Proof Δ (occurs (paths t) t x)) :
    Proof Δ (occurs (paths t) t (TreeScan.lhs x)) :=
  Lookup.childLeft (j := j) (.inr h) (transport eq v)

def cut (h : Proof Δ (Kind.cut.accepts x)) :
    Proof Δ (.eq x (cutCell (argument x) (TreeScan.ctx x) (TreeScan.lhs x) (TreeScan.rhs x))) :=
  ((cutTest x _ _ _ _ .one .one (.refl _) (.refl _) (.refl _) (.refl _)).elim h).conjLeft

def left (k : Kind) (ne : k ≠ .inst) (h : Proof Δ (condition k x))
    (v : Proof Δ (occurs (paths (Evaluation.lower e)) (Evaluation.lower e) x)) :
    Proof Δ (edge k.needL e (TreeScan.lhs x)) := by
  have nz := h.conjRight.conjLeft
  have j := h.conjLeft
  cases k with
  | clash | split => exact .refl _
  | inst => contradiction
  | keep => exact .conjIntro nz (one (j := 1) (by decide) (readKeep (x := x) (y := .one)
      (z := .zero) j).conjLeft v)
  | unpack =>
    have a := (unaryTest 3 unpackP bothP x _ _ _ .one .zero _ _ (.refl _) (.refl _)
      (.refl _) (.refl _) (.refl _)).elim j
    exact .conjIntro nz (one (j := 3) (by decide) a.conjLeft v)
  | witness =>
    have a := (unaryTest 6 (Lowering.fixed 10 (.proj 0)) witnessChild x _ _ _ .one .zero _ _
      (.refl _) (.refl _) (.refl _) (.refl _) (.refl _)).elim j
    exact .conjIntro nz (one (j := 6) (by decide) a.conjLeft v)
  | cut => exact .conjIntro nz (Lookup.childLeft (j := 2) (.inl rfl) (transport (cut j) v))

def right (k : Kind) (h : Proof Δ (condition k x))
    (v : Proof Δ (occurs (paths (Evaluation.lower e)) (Evaluation.lower e) x)) :
    Proof Δ (edge k.needR e (TreeScan.rhs x)) := by
  cases k with
  | cut =>
    exact .conjIntro h.conjRight.conjRight.conjLeft (Lookup.childRight (transport (cut h.conjLeft) v))
  | _ => exact .refl _
end Structural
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
set_option maxHeartbeats 250000

open Joint.Stock (entry)
variable {W G U V X B : Term 2} {σ : Slots 2 31}
variable (E : Engines) (m₀ : Nat) (u : Term 2) (fit : Space d)
local notation "T" => ForEngine.frame E m₀ d (TreeSyntax.guard u)
def deny (k : Kind) (p : Term 2) (cap : required ≤ d) (v : Admissible hypotheses σ W)
    (src : Proof Γ (MinimumFold.Pack.ContextCode.source.subst (Input.small p)))
    (env : Proof Γ (envOk (W.subst (Input.small p)) G))
    (launch : HistoryRow L Γ (W.subst (Input.small p)) G
      (entry T σ p (Bridge.source (scannerAt fit) (.var 0))))
    (more : HistoryRow L Γ (W.subst (Input.small p)) G
      (entry T σ p (remainingThree (scannerAt fit) (.var 0))))
    (h : Proof Γ (condition k X))
    (mem : Proof Γ (Lookup.occurs (Route.paths (Evaluation.lower (addressAt u p)))
      (Evaluation.lower (addressAt u p)) X)) :
    HistoryRow L Γ (W.subst (Input.small p)) G
      (Assembly.neg (equals (((T).expr (σ 0) (registerNode (.var 0))).subst (Input.small p))
        (target X))) := by
  let S := Rename.slot (Input.small p) T
  have ok := projected (Γ := Γ) E m₀ u p (d := d)
  have room := ((Slot.variableCapacity 29).fits S (Nat.max_le.mp fit.fits).2).lookup
  have r := Input.project (v.valid 0 0) p src
  simp only [expression,Formula.subst,Term.subst_binary,Term.subst_one] at r
  have t := tableAt (Γ := Γ) E m₀ u fit p
  let a : HistoryRow L Γ (W.subst (Input.small p)) G
      (S.form (direct (vector (reg σ p) X)) (obligation k.needL (scannerAt fit) (.var 2))) := by
    letI : Decidable (k = .inst) := by cases k <;> first | exact .isTrue rfl | exact .isFalse (by intro h; cases h)
    by_cases eq : k = .inst
    · subst k
      exact clashAt room ok env r (leaf d) (choices fit) (outer fit) (sufficient .clash cap)
        h.conjRight.conjLeft h.conjRight.conjRight.conjRight
    · exact active room.book.room.scan ok (validity u p) t env (valid X r) (leaf d) (choices fit)
        2 (X := TreeScan.lhs X) rfl k.needL (left k eq h mem)
  let b := active (L := L) room.book.room.scan ok (validity u p) t env (valid X r) (leaf d) (choices fit)
    3 (X := TreeScan.rhs X) rfl k.needR (right k h mem)
  rw [scopeSource _ _ _ _ X] at launch
  rw [scopeRemaining _ _ _ _ X] at more
  rw [scopeNode _ _ _ X]
  exact derive (q := scannerAt fit) k (sufficient k cap) room.book.room.scan ok env r launch more h.conjLeft a b
end Structural
end TimeTravelZF.Arithmetic.Certificate.Parameter.ScanTable.LaunchCode.ForEngine.Outer