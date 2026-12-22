import TimeTravelZF.CertificateSessionMinimumSeedProposalOuterLookupClosure
import TimeTravelZF.CertificateSessionMinimumSeedNumberMigrationQuoteCompile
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

namespace Lookup
open Route (paths follow holds entry bit child add)
variable {x y z s a b g l r d : Term n}
variable (P : Program 2)
set_option maxHeartbeats 165000

open Script.Scan (nonzeroTerm liveEq)
open Translation (lhsLt rhsLt)
def test := Descent.normalize (Test.code (closed P (.var 0) (.var 1)))
theorem sub (t z : Term n) :
    (closed P (.var 0) (.var 1)).subst (slots t z) = closed P t z := by
  simp only [closed,holds,Formula.subst,Term.subst_binary,Term.subst_one,Term.subst]
  rfl
def give (h : Proof Δ (closed P t z)) : Proof Δ (Prefix.holds (test P) t z) := by
  rw [← sub P] at h
  exact Descent.give ((Test.correct _ (.imp (.eq _ _) (.eq _ _))).give h)
def take (h : Proof Δ (Prefix.holds (test P) t z)) : Proof Δ (closed P t z) := by
  rw [← sub P]
  exact (Test.correct _ (.imp (.eq _ _) (.eq _ _))).take (Descent.take h)
def closure (t z : Term n) : Proof Δ (closed P t z) := by
  refine take P (Prefix.run _ ?_ t z)
  intro j Γ i d h
  refine casesOf (zeroCases i) ?_ ?_
  · exact liveEq (mapTwo (test P) (Proof.symmEq assumeEq) (.refl d)) (give P (empty P d))
  · let H := Formula.eq i (.unary .succ (.unary .pred i))
    have nz : Proof (H :: Γ) (nonzeroTerm i) := liveEq (Proof.symmEq assumeEq) (.succNotZero _)
    have e := (PairRange.nonempty nz).symmEq.eqTrans
      (mapTwo .nodeCode (.refl _) (PairRange.allPairs _).symmEq)
    have k := liveEq (mapTwo (Prefix.before _) e (.refl d)) (PRA.under H h)
    have left := take P (Prefix.get _ k (lhsLt _ _ _))
    have right := take P (Prefix.get _ k (rhsLt _ _ _))
    exact liveEq (mapTwo (test P) e.symmEq (.refl d)) (give P (node P _ left right))

def below (h : Proof Δ (holds P z t)) (a : Proof Δ (occurs (paths t) t x)) :
    Proof Δ (holds P z x) :=
  atMember (Route.test P) ((closure P t z).impElim h) a

variable {j : Nat}
def children (h : Proof Δ (holds P z (Route.cell j s a g l r))) :
    Proof Δ (Route.all P (Route.kids j l r) (pair z (Route.cell j s a g l r))) :=
  (Route.pull _ (Route.transport _ (Route.scanEq j s a g l r).symmEq (.refl _) (Route.unpack P h))).conjRight
def downLeft (k : j = 2 ∨ j = 1 ∨ j = 3 ∨ j = 6 ∨ j = 8)
    (h : Proof Δ (holds P z (Route.cell j s a g l r))) : Proof Δ (holds P z l) := by
  have v := children P h
  refine Route.pack P (shrink P false (Route.leftAt j s a g l r) ?_)
  by_cases e : j = 2
  · subst j
    exact (split P (l := Route.add false (paths l)) (r := Route.add true (paths r)) v).conjLeft
  have eq : Route.kids j l r = Route.add false (paths l) := by
    rcases k with h | rfl | rfl | rfl | rfl
    · contradiction
    all_goals rfl
  rw [eq] at v
  exact v
def downRight (h : Proof Δ (holds P z (Route.cell 2 s a g l r))) : Proof Δ (holds P z r) := by
  have v := children P h
  exact Route.pack P (shrink P true (Route.rightAt _ _ _ _ _ _)
    (split P (l := Route.add false (paths l)) (r := Route.add true (paths r)) v).conjRight)

def childLeft (k : j = 2 ∨ j = 1 ∨ j = 3 ∨ j = 6 ∨ j = 8)
    (v : Proof Δ (occurs (paths t) t (Route.cell j s a g l r))) : Proof Δ (occurs (paths t) t l) := by
  let H := Route.closed different l t
  have h : Proof (H :: Δ) H := .logical (.premise .zero)
  have b := below different (Route.pack _ h) (PRA.under _ v)
  exact .impIntro ((unequalAt (top different (downLeft different k b))).impElim (.refl _))
def childRight (v : Proof Δ (occurs (paths t) t (Route.cell 2 s a g l r))) :
    Proof Δ (occurs (paths t) t r) := by
  let H := Route.closed different r t
  have h : Proof (H :: Δ) H := .logical (.premise .zero)
  have b := below different (Route.pack _ h) (PRA.under _ v)
  exact .impIntro ((unequalAt (top different (downRight different b))).impElim (.refl _))
end Lookup
end TimeTravelZF.Arithmetic.Certificate.Parameter.ScanTable.LaunchCode.ForEngine.Outer