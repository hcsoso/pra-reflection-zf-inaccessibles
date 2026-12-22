import TimeTravelZF.CertificateSessionMinimumSeedProposalOuterOpenAssemble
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

namespace Elevate
open Inaccessible.Induction Inaccessible.Induction.Provenance Restart.Cutoff.Guarded
open Dynamic.Session.PhysicalLaunch.NumberSite.Fabric.Step.Total (Spec)
open Script.Scan (nonzeroTerm liveEq)
open Transfer Aux Aux.Replay
open Translation (lhsLt rhsLt)
open Indexed (W fetch)
open Substitution (lift)
open Opening (R C Rmap Cmap)
open Target (l r)
open RenameCode (shift)
variable {x y a b d m i j w z k u v : Term n} {p q s : Program 2} {f g : Program 3}
attribute [local irreducible] Arithmetic.Certificate.program
set_option maxHeartbeats 140000

def run (x d : Term n) := Term.ternary RenameCode.rename x d .one
def key (x d : Term n) := WidthScan.key x d
def code (x d : Term n) := Term.binary (paramCourse RenameCode.step) (key x d) .one
def row (x d : Term n) := slots (key x d) (.binary (paramTable RenameCode.step) (key x d) .one)
def env (x d : Term n) := Scan.inputs (key x d) (.binary (paramTable RenameCode.step) (key x d) .one) .one
def two (p : Program 2) (x d a : Term n) := Formula.eq (.app p (row x d)) a
def three (f : Program 3) (x d a : Term n) := Formula.eq (.app f (env x d)) a
def atCode (x d : Term n) : Proof Δ (.eq (run x d) (code x d)) := by
  let σ := Scan.inputs x d .one
  exact binaryComp (paramCourse RenameCode.step) _ _ σ
    ((binaryComp Indexed.address _ _ σ (.equation (.proj 0 σ))
      (.equation (.proj 1 σ))).eqTrans (addressEq _ _)) (.equation (.proj 2 σ))
def expose (x d : Term n) : Proof Δ (.eq (run x d) (.app RenameCode.step (env x d))) :=
  (atCode x d).eqTrans (courseEquation _ _ _)
def liftEq (h : Proof Δ (two p x d a)) : Proof Δ (three (lift p) x d a) :=
  (binaryComp p _ _ (env x d) (.equation (.proj 0 _)) (.equation (.proj 1 _))).eqTrans h
def src (x d : Term n) : Proof Δ (two Indexed.X x d x) :=
  (unaryComp .leftCode _ (row x d) (.equation (.proj 0 _))).eqTrans
    (pairFields.left x (WidthScan.reserve x d))
def depth (x d : Term n) : Proof Δ (two W x d d) := by
  let σ := row x d
  have i : Proof Δ (.eq (.app (.proj 0) σ) (key x d)) := .equation (.proj 0 σ)
  exact (binaryComp .sub _ _ σ (binaryComp .sub _ _ σ
    (unaryComp .rightCode _ σ i) (unaryComp .leftCode _ σ i))
    (unaryComp .leftCode _ σ i)).eqTrans (WidthScan.extract _ _)
def prior (h : Proof Δ (two p x d a)) (e : Proof Δ (two q x d b))
    (lt : Proof Δ (Internal.lower (key x d) (.unary .succ (key a b)))) :
    Proof Δ (three (lift (fetch p q)) x d (run a b)) := by
  let σ := row x d
  have ad := binaryComp .pairCode _ _ σ h (binaryComp .add _ _ σ h (binaryComp .add _ _ σ h e))
  exact liftEq ((ternaryComp .readTable _ _ _ σ (.equation (.proj 0 _)) (.equation (.proj 1 _)) ad).eqTrans
    ((TreeScan.paramRead RenameCode.step .one lt).eqTrans (atCode a b).symmEq))
def hit (j : Nat) (t : Proof Δ (two (Scan.MP.lhs Indexed.X) x d (.numeral j)))
    (g : Program 3) (h : Proof Δ (three f x d a)) :
    Proof Δ (three (RenameCode.branch j f g) x d a) := by
  have u : Proof Δ (two (Symbol.flag (Scan.MP.lhs Indexed.X) (constNat 2 j)) x d .one) :=
    gateIntro t (constantAt j (row x d)) (.refl _) (constantAt 1 (row x d))
  exact takeSucc _ g f (env x d) (liftEq u) h
def skip {i j : Nat} (lt : i < j) (g : Program 3)
    (h : Proof Δ (three f (tagTerm j x) d a)) :
    Proof Δ (three (RenameCode.branch i g f) (tagTerm j x) d a) := by
  let σ := row (tagTerm j x) d
  have tag := MP.left (src (Δ := Δ) (tagTerm j x) d)
  have v := subtract (Δ := Δ) j i
  have hd : j-i = (j-i-1)+1 := by omega
  rw [hd] at v
  have u : Proof Δ (two (Symbol.flag (Scan.MP.lhs Indexed.X) (constNat 2 i)) (tagTerm j x) d .zero) :=
    (gateEquation _ _ _ σ tag (constantAt i σ)).eqTrans
      ((mapThree .ifZero v (.refl _) (.refl _)).eqTrans (succBranch _ _ _))
  exact takeZero _ f g (env (tagTerm j x) d) (liftEq u) h
end Elevate
end TimeTravelZF.Arithmetic.Certificate.Parameter.ScanTable.LaunchCode.ForEngine.Outer