import TimeTravelZF.CertificateSessionMinimumSeedScannerEngineChainObjectIndex
import TimeTravelZF.CertificateSessionMinimumSeedProposalOuterOpenBinder
import TimeTravelZF.CertificateInstanceRaise
set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Uniform.Fields.SeedScanner.ObjectRoom
open Program PRLogic PRA Scan Scan.MP Assembly
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open TreeScan.Travel.Agreement hiding project
open Translation (split leftAt rightAt fromLeft fromRight fromTail fromDeeper)
open Script.Scan (nonzeroTerm liveEq scopeValue needLive)
open TreeScan (boundArity joinValue extendBound slotBound scopedBy replaceBound)
open ArityProgram (termArity atomArity formulaArity)
open Bounds (inForm inTerm fitsWidth)
open Inaccessible.Induction
open TreeScan.Travel (pair fst snd)
variable {n : Nat} {Δ : List (Formula n)} {m w d v x y a b p q z : Term n}
set_option maxRecDepth 8000
set_option maxHeartbeats 300000
set_option pp.maxSteps 100

open Bounds (combine val field leftField rightField rowStep branch oneChild twoChildren combined fstAt sndAt)

namespace Instantiate
open Arity.Rename (rn)
open Walk (Mode)
variable {k h u i j : Term n} {f : Program 2}

open TreeScan
open Parameter.ScanTable.LaunchCode.ForEngine.Outer.Elevate (room enough small tagMap joinMap)
open Rename.Target (entry)
variable {c r t l g : Term n}

def loc (d k a b : Term n) := Formula.eq (Shifts.act d k a) b
def rule (m d k a b : Term n) := Formula.imp (Internal.lower m d)
  (.imp (Internal.lower (room m d) a) (.eq (Rename.Target.entry instantiateIndex a (room m d) (pair m k)) b))

def action (h : Proof Δ (Internal.lower m d)) (p : Proof Δ (loc d k x y)) :
    Proof Δ (.eq (Rename.act instantiateIndex (pair m k) (room m d) x) y) :=
  (mapThree (underBinders instantiateIndex) (.refl _)
    ((mapTwo .sub ((pairFields.left m k).eqTrans h.symmEq) (.refl (room m d))).eqTrans
      (cancelAdd _ _)) (pairFields.right _ _)).eqTrans p

def atPair (j : Nat) (lt : j < 3) (m : Term n) (l : Proof Δ (loc d k a b)) (r : Proof Δ (loc d k x y)) :
    Proof Δ (rule m d k (joinCode j a x) (joinCode j b y)) := by
  have h : Proof (Internal.lower m d :: Δ) (Internal.lower m d) := assumeEq
  exact .impIntro (.impIntro (PRA.under _ ((Rename.Target.atPair instantiateIndex j lt a x _ _).eqTrans
    (joinMap j (action h (PRA.under _ l)) (action h (PRA.under _ r))))))

def atRoof (m : Term n) (l : Proof Δ (loc d k a b)) :
    Proof Δ (rule m d k (tagTerm 3 a) (tagTerm 3 b)) := by
  have h : Proof (Internal.lower m d :: Δ) (Internal.lower m d) := assumeEq
  exact .impIntro (.impIntro (PRA.under _ ((Rename.Target.atRoof instantiateIndex a _ _).eqTrans
    (tagMap 3 (action h (PRA.under _ l))))))
def atBank (m : Term n) (l : Proof Δ (loc d k a b)) :
    Proof Δ (rule m d k (tagTerm 4 a) (tagTerm 4 b)) := by
  have h : Proof (Internal.lower m d :: Δ) (Internal.lower m d) := assumeEq
  exact .impIntro (.impIntro (PRA.under _ ((Rename.Target.atBank instantiateIndex a _ _).eqTrans
    (tagMap 4 (action h (PRA.under _ l))))))
def atRow (m x : Term n) (l : Proof Δ (loc d k a b)) :
    Proof Δ (rule m d k (joinCode 5 x a) (joinCode 5 x b)) := by
  have h : Proof (Internal.lower m d :: Δ) (Internal.lower m d) := assumeEq
  exact .impIntro (.impIntro (PRA.under _ ((Rename.Target.atRow instantiateIndex x a _ _).eqTrans
    (joinMap 5 (.refl _) (action h (PRA.under _ l))))))

def atEq (m d k a : Term n) : Proof Δ (rule m d k (tagTerm 6 a) (tagTerm 6 a)) :=
  .impIntro (.impIntro (Rename.Target.atNumEq _ _ _ _))
def atLt (m d k a : Term n) : Proof Δ (rule m d k (tagTerm 7 a) (tagTerm 7 a)) :=
  .impIntro (.impIntro (Rename.Target.atLt _ _ _ _))

def at8 (h : Proof Δ (rule m d k x y)) : Proof Δ (rule m d k (tagTerm 8 x) (tagTerm 8 y)) := by
  let H := Internal.lower m d
  let K := Internal.lower (room m d) (tagTerm 8 x)
  have a : Proof (K :: H :: Δ) H := .logical (.premise (.succ .zero))
  have f : Proof (K :: H :: Δ) K := assumeEq
  have v := ((PRA.under K (PRA.under H h)).impElim a).impElim (withinPrev (extendBound f (bodySmaller _ _)))
  exact .impIntro (.impIntro ((Rename.Target.atNeg _ _ _ _ f).eqTrans (tagMap 8 v)))
def at11 (h : Proof Δ (rule m d k x y)) : Proof Δ (rule m d k (tagTerm 11 x) (tagTerm 11 y)) := by
  let H := Internal.lower m d
  let K := Internal.lower (room m d) (tagTerm 11 x)
  have a : Proof (K :: H :: Δ) H := .logical (.premise (.succ .zero))
  have f : Proof (K :: H :: Δ) K := assumeEq
  have v := ((PRA.under K (PRA.under H h)).impElim a).impElim (withinPrev (extendBound f (bodySmaller _ _)))
  exact .impIntro (.impIntro ((small _ _ _ _ f).eqTrans (tagMap 11 v)))
def at9 (h : Proof Δ (rule m d k x y)) (l : Proof Δ (rule m d k a b)) :
    Proof Δ (rule m d k (joinCode 9 x a) (joinCode 9 y b)) := by
  let H := Internal.lower m d
  let K := Internal.lower (room m d) (joinCode 9 x a)
  have u : Proof (K :: H :: Δ) H := .logical (.premise (.succ .zero))
  have f : Proof (K :: H :: Δ) K := assumeEq
  have v := ((PRA.under K (PRA.under H h)).impElim u).impElim (withinPrev (extendBound f (leftSmaller _ _ _)))
  have w := ((PRA.under K (PRA.under H l)).impElim u).impElim (withinPrev (extendBound f (rightSmaller _ _ _)))
  exact .impIntro (.impIntro ((Rename.Target.atJoin _ _ _ _ _ f).eqTrans (joinMap 9 v w)))

def at10 (h : Proof Δ (rule m (.unary .succ d) k x y)) :
    Proof Δ (rule m d k (tagTerm 10 x) (tagTerm 10 y)) := by
  let H := Internal.lower m d
  let K := Internal.lower (room m d) (tagTerm 10 x)
  let Γ := K :: H :: Δ
  have a : Proof Γ H := .logical (.premise (.succ .zero))
  have f : Proof Γ K := assumeEq
  have fit := extendBound f (bodySmaller _ _)
  have eq := Internal.subSucc (Δ := Γ) m d
  have r := ((PRA.under K (PRA.under H h)).impElim (enough a fit)).impElim
    (replaceBound eq.symmEq (.refl _) (prevAllowance fit))
  have child := mapTwo (paramCourse (Rename.Target.step instantiateIndex))
    (mapTwo .pairCode (.refl x) eq.symmEq) (.refl (pair m k))
  exact .impIntro (.impIntro ((Rename.Target.atExists _ _ _ _ f).eqTrans (tagMap 10 (child.eqTrans r))))

def finish (h : Proof Δ (rule x .zero k x y)) : Proof Δ (.eq (Inst.result x k) y) := by
  have a := h.impElim (withinOf (zeroAdd x))
  have b := a.impElim (replaceBound (subZero x).symmEq (.refl x) (withinSelf x))
  exact (Commute.launch _ x k).eqTrans ((mapTwo (paramCourse (Rename.Target.step instantiateIndex))
    (mapTwo .pairCode (.refl _) (subZero _).symmEq) (.refl _)).eqTrans b)

end Instantiate
end TimeTravelZF.Arithmetic.Certificate.Uniform.Fields.SeedScanner.ObjectRoom
