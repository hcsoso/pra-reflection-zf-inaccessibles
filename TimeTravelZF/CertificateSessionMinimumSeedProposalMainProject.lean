import TimeTravelZF.CertificateSessionMinimumSeedProposalMainCollect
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

open MinimumFold.Pack.ContextCode (shrink localize)
open Inaccessible.Deduction.Permanent.Merge.Reserve.History (numberSubst)
open PathFold.Packed
open Joint (frameAt)


abbrev ambient := MinimumFold.Pack.ContextCode.assumptions
abbrev slotAt (R : Engines) (k d : Nat) (u : Term 2) :=
  Rename.slot shrink (ForEngine.frame R k d u)

def projected (W : Term 2) (h : Proof hypotheses (TreeSyntax.ok A)) :
    Proof (ambient W) (TreeSyntax.ok (A.subst shrink)) := by
  have r := localize W h
  simp only [TreeSyntax.ok, Verify.Grammar.valid,Formula.subst,Term.subst_binary,
    Term.subst_zero,Term.subst_one] at r
  exact r

def anchored (W : Term 2) (h : Proof hypotheses
    (.eq (TreeScan.ctx (Evaluation.lower B)) (TreeScan.push (Evaluation.raw A) .zero))) :
    Proof (ambient W) (.eq (TreeScan.ctx (Evaluation.lower (B.subst shrink)))
      (TreeScan.push (Evaluation.raw (A.subst shrink)) .zero)) := by
  have r := localize W h
  simp only [TreeScan.ctx,TreeScan.fields,hd,TreeScan.push,Evaluation.lower,Evaluation.raw,
    Formula.subst,Term.subst_unary,Term.subst_binary,Term.subst_zero] at r
  exact r

theorem subTable (z : Term 2) :
    (PathCode.table z).subst shrink = PathCode.table (z.subst shrink) := by
  simp only [PathCode.table,PathCode.start,PathCode.binary,PathCode.unary,GateCode.app,
    cons,Term.subst_binary,Term.subst_unary,numberSubst,Term.subst_zero]

theorem subClosed (x y : Term 2) :
    (ScannerCode.closed x y).subst shrink =
      ScannerCode.closed (x.subst shrink) (y.subst shrink) := by
  simp only [ScannerCode.closed,ScannerCode.node,ScannerCode.pair,ScannerCode.fixedP,
    PathCode.guard,PathCode.branch,PathCode.start,PathCode.binary,PathCode.unary,
    GateCode.threeArgs,GateCode.app,cons,Term.subst_binary,numberSubst,Term.subst_zero]

variable (R : Engines) (k : Nat) (u : Term 2) (fit : Space d)

def mainCodeAt (W : Term 2) :
    (slotAt R k d u).compiled (ambient W)
      (ScannerCode.closed (bad.subst shrink) ((address u).subst shrink)) (leaf d) := by
  rw [← subClosed]
  exact mainCode (slotAt R k d u)

def tableCodeAt (W : Term 2) :
    (slotAt R k d u).compiled (ambient W)
      (PathCode.table ((address u).subst shrink)) (outer fit) := by
  rw [← subTable]
  exact auxCode (slotAt R k d u) ⟨1,Nat.lt_trans (by decide : 1 < 3) fit.wide⟩

def required := max capacityFor.width ctxWidth

def statementAt (fit : Space d) :=
  precursor (leaf d) (choices fit) (outer fit) (.var (n := 31) 0)

def RootContext (u : Term 2) :=
  Proof hypotheses (.eq (TreeScan.ctx (Evaluation.lower (address u)))
    (TreeScan.push (Evaluation.raw bad) .zero))

def build (cap : required ≤ d) (v : Admissible hypotheses σ W)
    (addr : Proof hypotheses (TreeSyntax.ok (address u))) (shape : RootContext u) :
    HistoryRow L (ambient W) (W.subst shrink) (.var 1)
      (((ForEngine.frame R k d u).form (direct (σ 0)) (statementAt fit)).subst shrink) := by
  rw [Rename.slotForm]
  let S := slotAt R k d u
  have good := MinimumFold.Pack.ContextCode.symbols W (ForEngine.good R k d u)
  have valid := MinimumFold.Pack.ContextCode.valid v
  have ctx : Proof (ambient W) (envOk (W.subst shrink) (.var 1)) := .logical (.premise .zero)
  have room := (Slot.variableCapacity 29).fits S (Nat.max_le.mp fit.fits).2
  have a := projected W (A := bad) TreeSyntax.badOk
  have b := projected W addr
  let j := derive (L := L) room.lookup.book.room (capacityFor.fits S (Nat.max_le.mp cap).1)
    (Nat.max_le.mp cap).2 good a b (mainCodeAt R k u W) (tableCodeAt R k u fit W)
    (anchored W shape) ctx (valid.valid 0 0) (choices fit)
  exact j

end ForEngine.Outer.Main
end TimeTravelZF.Arithmetic.Certificate.Parameter.ScanTable.LaunchCode
