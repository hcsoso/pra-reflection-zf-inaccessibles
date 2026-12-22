import TimeTravelZF.CertificateSessionMinimumSeedProposalOuterStructuralDeny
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

open Script.Scan (liveEq)
open Lowering
open TreeScan (present push)
namespace Build
variable {i j : Nat}
def positive (s a g l r : Term n) : Proof Δ (nonzeroTerm (Route.cell j s a g l r)) :=
  liveEq (nodeEq _ _).symmEq (.succNotZero _)
def clashCellOk (yes : Proof Δ (present g a)) (no : Proof Δ (present g (tagTerm 8 a))) :
    Proof Δ (Kind.clash.accepts (clashCell a g)) :=
  (clashTest (clashCell a g) a g .zero .zero (cellArgument _ _ _ _ _ _)
    (cellContext _ _ _ _ _)).intro (.conjIntro (.refl _) (.conjIntro yes no))
def clash (yes : Proof Δ (present g a)) (no : Proof Δ (present g (tagTerm 8 a))) :
    Proof Δ (condition .clash (clashCell a g)) :=
  .conjIntro (clashCellOk yes no) (.conjIntro (.refl _) (.conjIntro (.refl _) (.refl _)))

def unary {k : Kind} (lk : k.needL = true) (rk : k.needR = false)
    (tk : ∀ x : Term n, tip k x = Formula.eq .one .one)
    (a g : Term n) (live : Proof Δ (nonzeroTerm l))
    (ok : Proof Δ (k.accepts (unaryCell j a g l))) :
    Proof Δ (condition k (unaryCell j a g l)) := by
  unfold condition
  rw [lk,rk,tk]
  exact .conjIntro ok (.conjIntro (liveEq (cellLeft _ _ _ _ _).symmEq live)
    (.conjIntro (.refl _) (.refl _)))
def keep (sub : Proof Δ (TreeScan.Travel.sub a g)) (h : Proof Δ (.eq (TreeScan.ctx l) a))
    (live : Proof Δ (nonzeroTerm l)) : Proof Δ (condition .keep (unaryCell 1 a g l)) := by
  let x := unaryCell 1 a g l
  have f : Proof Δ (.eq (argument x) a) := cellArgument _ _ _ _ _ _
  have t : Proof Δ (.eq (TreeScan.ctx x) g) := cellContext _ _ _ _ _
  have e : Proof Δ (.eq (TreeScan.lhs x) l) := cellLeft _ _ _ _ _
  refine unary rfl rfl (fun _ => rfl) a g live (writeKeep (x := x) (y := .one) (z := .zero) ?_)
  have s := (mapTwo Lists.included f t).eqTrans sub
  have c := (ctxMap e).eqTrans (h.eqTrans f.symmEq)
  exact .conjIntro (mapTwo .nodeCode (mapTwo .pairCode (.refl _)
    (mapTwo .pairCode (mapTwo .nodeCode (.refl _) f.symmEq) t.symmEq))
    (mapTwo .pairCode e.symmEq (.refl _))) (.conjIntro s (.conjIntro c (.refl _)))
def cut (hl : Proof Δ (.eq (TreeScan.ctx l) (TreeScan.push a g)))
    (hr : Proof Δ (.eq (TreeScan.ctx r) (deniedCtx a g)))
    (ll : Proof Δ (nonzeroTerm l)) (lr : Proof Δ (nonzeroTerm r)) :
    Proof Δ (condition .cut (cutCell a g l r)) := by
  let x := cutCell a g l r
  have e : Proof Δ (.eq (TreeScan.lhs x) l) := cellLeft _ _ _ _ _
  have f : Proof Δ (.eq (TreeScan.rhs x) r) := cellRight _ _ _ _ _
  have k := (cutTest x a g l r .one .one (cellArgument _ _ _ _ _ _)
    (cellContext _ _ _ _ _) e f).intro (.conjIntro (.refl _) (.conjIntro hl
      (.conjIntro hr (.conjIntro (.refl _) (.refl _)))))
  exact .conjIntro k (.conjIntro (liveEq e.symmEq ll)
    (.conjIntro (liveEq f.symmEq lr) (.refl _)))

def unpack (mem : Proof Δ (present g (targetJoin a b)))
    (h : Proof Δ (.eq (TreeScan.ctx l) (TreeScan.push a (TreeScan.push b g))))
    (live : Proof Δ (nonzeroTerm l)) :
    Proof Δ (condition .unpack (unaryCell 3 (pair a b) g l)) := by
  let x := unaryCell 3 (pair a b) g l
  have c := (bothEq (Δ := Δ) (pair a b) g).eqTrans (mapTwo .nodeCode (pairFields.left a b)
    (mapTwo .nodeCode (pairFields.right a b) (.refl _)))
  exact unary rfl rfl (fun _ => rfl) _ _ live
    ((unaryTest 3 unpackP bothP x (pair a b) g l .one .zero _ _ (cellArgument _ _ _ _ _ _)
      (cellContext _ _ _ _ _) (cellLeft _ _ _ _ _) (unpackEq _ _) c).intro
        (.conjIntro (.refl _) (.conjIntro mem (.conjIntro h (.refl _)))))
def witness (mem : Proof Δ (present g (tagTerm 10 a)))
    (h : Proof Δ (.eq (TreeScan.ctx l) (TreeScan.push a (imageOf Commute.targetLift g))))
    (live : Proof Δ (nonzeroTerm l)) :
    Proof Δ (condition .witness (unaryCell 6 a g l)) := by
  let x := unaryCell 6 a g l
  let σ := slots a g
  have i : Proof Δ (.eq (.app (.proj 0) σ) a) := .equation (.proj 0 σ)
  have v : Proof Δ (.eq (.app (.proj 1) σ) g) := .equation (.proj 1 σ)
  have c := binaryComp .nodeCode _ _ σ i (unaryComp (imageP Commute.targetLift) _ σ v)
  exact unary rfl rfl (fun _ => rfl) _ _ live
    ((unaryTest 6 (fixed 10 (.proj 0)) witnessChild x a g l .one .zero _ _
      (cellArgument _ _ _ _ _ _) (cellContext _ _ _ _ _) (cellLeft _ _ _ _ _) (fixedEq 10 i) c).intro
        (.conjIntro (.refl _) (.conjIntro mem (.conjIntro h (.refl _)))))
def split (l : Proof Δ (present g a)) (r : Proof Δ (present g b))
    (no : Proof Δ (present g (tagTerm 8 (targetJoin a b)))) :
    Proof Δ (condition .split (terminal a b g)) := by
  have arg : Proof Δ (.eq (argument (terminal a b g)) (pair a b)) :=
    cellArgument _ _ _ _ _ _
  have chk := (splitTest (terminal a b g) a b g .zero .zero
    ((mapOne .leftCode arg).eqTrans (pairFields.left _ _))
    ((mapOne .rightCode arg).eqTrans (pairFields.right _ _)) (cellContext _ _ _ _ _)).intro
      (.conjIntro (.refl _) (.conjIntro l (.conjIntro r no)))
  exact .conjIntro chk (.conjIntro (.refl _) (.conjIntro (.refl _) (.refl _)))
end Build
end Structural
end TimeTravelZF.Arithmetic.Certificate.Parameter.ScanTable.LaunchCode.ForEngine.Outer