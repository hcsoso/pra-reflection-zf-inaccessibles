import TimeTravelZF.CertificateSessionMinimumSeedProposalOuterOpenReadAtoms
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

open Rename (act)
open Rename.Target (entry)

def room (m d : Term n) := Term.binary .sub m d
def param (m : Term n) := pair m .zero
def mapped (m d x : Term n) := entry liftIndex x (room m d) (param m)
def agree (m d x : Term n) := Formula.eq (R (run x d)) (mapped m d (R x))
def law (m d x : Term n) := Formula.imp (Internal.lower m d)
  (.imp (Internal.lower (room m d) (R x)) (agree m d x))

def mappedEq (m d : Term n) (e : Proof Δ (.eq x y)) :
    Proof Δ (.eq (mapped m d x) (mapped m d y)) :=
  mapTwo (paramCourse (Rename.Target.step liftIndex)) (mapTwo .pairCode e (.refl _)) (.refl _)
def shiftAct (h : Proof Δ (Internal.lower m d)) (x : Term n) :
    Proof Δ (.eq (act liftIndex (param m) (room m d) x) (bump d x)) :=
  mapThree (underBinders liftIndex) (.refl _)
    ((mapTwo .sub ((pairFields.left m .zero).eqTrans h.symmEq) (.refl (room m d))).eqTrans
      (cancelAdd _ _)) (pairFields.right _ _)
def tagMap (j : Nat) (h : Proof Δ (.eq x y)) :
    Proof Δ (.eq (tagTerm j x) (tagTerm j y)) := mapTwo .nodeCode (.refl _) h
def joinMap (j : Nat) (h : Proof Δ (.eq x y)) (k : Proof Δ (.eq a b)) :
    Proof Δ (.eq (joinCode j x a) (joinCode j y b)) :=
  tagMap j (mapTwo .pairCode h k)

def small (s : Program 2) (a r k : Term n) (fit : Proof Δ (Internal.lower r (tagTerm 11 a))) :
    Proof Δ (.eq (entry s (tagTerm 11 a) r k) (tagTerm 11 (entry s a r k))) := by
  let xs := Rename.Target.args s (tagTerm 11 a) r k
  have t := Rename.Target.top (Δ := Δ) s 11 a r k
  have out := Rename.Target.read (Rename.Target.payload s 11 a r k)
    (Rename.Target.allowance s _ r k) (sameLevel fit (bodySmaller _ _))
  refine (courseEquation (Rename.Target.step s) (Rename.key (tagTerm 11 a) r) k).eqTrans ?_
  unfold Rename.Target.step
  exact binaryComp .nodeCode _ _ xs t (skipLt 3 8 _ t (skipLt 8 3 _ t
    (skipLt 9 2 _ t (skipLt 10 1 _ t (skipLt 11 0 _ t out)))))

def atomic (h : Proof Δ (.eq (run x d) u)) (e : Proof Δ (.eq (R x) a))
    (t : Proof Δ (.eq (R u) b)) (f : Proof Δ (.eq (mapped m d a) b)) : Proof Δ (agree m d x) :=
  (Rmap h).eqTrans (t.eqTrans ((mappedEq m d e).eqTrans f).symmEq)
def atom0 (m d x y : Term n) : Proof Δ (law m d (joinCode 0 x y)) := by
  let Γ := Internal.lower (room m d) (R (joinCode 0 x y)) :: Internal.lower m d :: Δ
  have h : Proof Γ (Internal.lower m d) := .logical (.premise (.succ .zero))
  exact .impIntro (.impIntro (atomic (run0 x y d) (read0 x y) (read0 _ _)
    ((Rename.Target.atPair liftIndex 0 (by decide) x y _ _).eqTrans (joinMap 0 (shiftAct h x) (shiftAct h y)))))
def atom1 (m d x y : Term n) : Proof Δ (law m d (joinCode 1 x y)) := by
  let Γ := Internal.lower (room m d) (R (joinCode 1 x y)) :: Internal.lower m d :: Δ
  have h : Proof Γ (Internal.lower m d) := .logical (.premise (.succ .zero))
  exact .impIntro (.impIntro (atomic (run1 x y d) (read1 x y) (read1 _ _)
    ((Rename.Target.atPair liftIndex 1 (by decide) x y _ _).eqTrans (joinMap 1 (shiftAct h x) (shiftAct h y)))))
def atom2 (m d x y : Term n) : Proof Δ (law m d (joinCode 2 x y)) := by
  let Γ := Internal.lower (room m d) (R (joinCode 2 x y)) :: Internal.lower m d :: Δ
  have h : Proof Γ (Internal.lower m d) := .logical (.premise (.succ .zero))
  exact .impIntro (.impIntro (atomic (run2 x y d) (read2 x y) (read2 _ _)
    ((Rename.Target.atPair liftIndex 2 (by decide) x y _ _).eqTrans (joinMap 2 (shiftAct h x) (shiftAct h y)))))
def atom3 (m d x : Term n) : Proof Δ (law m d (tagTerm 3 x)) := by
  let Γ := Internal.lower (room m d) (R (tagTerm 3 x)) :: Internal.lower m d :: Δ
  have h : Proof Γ (Internal.lower m d) := .logical (.premise (.succ .zero))
  exact .impIntro (.impIntro (atomic (run3 x d) (read3 x) (read3 _)
    ((Rename.Target.atRoof liftIndex x _ _).eqTrans (tagMap 3 (shiftAct h x)))))
def atom4 (m d x : Term n) : Proof Δ (law m d (tagTerm 4 x)) := by
  let Γ := Internal.lower (room m d) (R (tagTerm 4 x)) :: Internal.lower m d :: Δ
  have h : Proof Γ (Internal.lower m d) := .logical (.premise (.succ .zero))
  exact .impIntro (.impIntro (atomic (run4 x d) (read4 x) (read4 _)
    ((Rename.Target.atBank liftIndex x _ _).eqTrans (tagMap 4 (shiftAct h x)))))
def atom5 (m d x y : Term n) : Proof Δ (law m d (joinCode 5 x y)) := by
  let Γ := Internal.lower (room m d) (R (joinCode 5 x y)) :: Internal.lower m d :: Δ
  have h : Proof Γ (Internal.lower m d) := .logical (.premise (.succ .zero))
  exact .impIntro (.impIntro (atomic (run5 x y d) (read5 x y) (read5 _ _)
    ((Rename.Target.atRow liftIndex _ _ _ _).eqTrans (joinMap 5 (.refl _) (shiftAct h y)))))
def atom6 (m d x y : Term n) : Proof Δ (law m d (joinCode 6 x y)) := by
  let Γ := Internal.lower (room m d) (R (joinCode 6 x y)) :: Internal.lower m d :: Δ
  have _h : Proof Γ (Internal.lower m d) := .logical (.premise (.succ .zero))
  exact .impIntro (.impIntro (atomic (run6 x y d) (read6 x y) (read6 _ _)
    (Rename.Target.atNumEq liftIndex _ _ _)))
def atom7 (m d x y : Term n) : Proof Δ (law m d (joinCode 7 x y)) := by
  let Γ := Internal.lower (room m d) (R (joinCode 7 x y)) :: Internal.lower m d :: Δ
  have _h : Proof Γ (Internal.lower m d) := .logical (.premise (.succ .zero))
  exact .impIntro (.impIntro (atomic (run7 x y d) (read7 x y) (read7 _ _)
    (Rename.Target.atLt liftIndex _ _ _)))
end Elevate
end TimeTravelZF.Arithmetic.Certificate.Parameter.ScanTable.LaunchCode.ForEngine.Outer