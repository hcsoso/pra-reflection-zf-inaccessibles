import TimeTravelZF.CertificateSessionMinimumSeedProposalOuterLookupMember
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
open Lowering (tagP bodyP)
def top (h : Proof Δ (holds P z t)) : Proof Δ (.eq (.binary P z t) .one) := by
  let k := Positive.suffix (Δ := Δ) t
  have b := Route.pull P (Route.transport P k.2.symmEq (.refl _) (Route.unpack P h))
  exact (mapTwo P (.refl z) (Route.nil t).symmEq).eqTrans
    ((Route.point P .zero t).symmEq.eqTrans b.conjLeft)

def closed (t z : Term n) := Formula.imp (holds P z t) (holds (Route.test P) z t)
def tails (xs z t : Term n) := Formula.imp (Route.all P xs (pair z t))
    (Route.all (Route.test P) xs (pair z t))
def transfer (e : Proof Δ (.eq x y)) (h : Proof Δ (tails P y z t)) :
    Proof Δ (tails P x z t) := by
  refine .impIntro (Route.transport _ (PRA.under _ e) (.refl _) ?_)
  exact (PRA.under _ h).impElim (Route.transport _ (PRA.under _ e.symmEq) (.refl _)
    (.logical (.premise .zero)))
def nil (z t : Term n) : Proof Δ (tails P .zero z t) := .impIntro (Route.allNil _ _)
def selectTail {s a b : Program 2} {σ : Fin 2 → Term n}
    (l : Proof Δ (tails P (.app a σ) z t)) (r : Proof Δ (tails P (.app b σ) z t)) :
    Proof Δ (tails P (.app (ifOne s a b) σ) z t) := by
  let F := Formula.eq (.app s σ) .one
  refine casesOf (P := F) (Q := F.neg) (.impIntro (.logical (.premise .zero))) ?_ ?_
  · exact transfer P (Orient.selectYes assumeEq (.refl _)) (PRA.under F l)
  · exact transfer P (Orient.selectNo (.logical (.premise .zero)) (.refl _)) (PRA.under F.neg r)
def combine (l : Proof Δ (tails P x z t)) (r : Proof Δ (tails P y z t)) :
    Proof Δ (tails P (cat x y) z t) := by
  let A := Route.all P (cat x y) (pair z t)
  have k := split P (Δ := A :: Δ) (l := x) (r := y) (d := pair z t) (.logical (.premise .zero))
  exact .impIntro (Route.merge _ ((PRA.under _ l).impElim k.conjLeft)
    ((PRA.under _ r).impElim k.conjRight))
def extend (b : Bool) (e : Proof Δ (.eq (Route.child (bit b) t) x))
    (r : Proof Δ (closed P x z)) :
    Proof Δ (tails P (Route.add b (paths x)) z t) := by
  refine .impIntro (Route.grow _ b (PRA.under _ e) ?_)
  exact Route.unpack _ ((PRA.under _ r).impElim (Route.pack _ (shrink P b (PRA.under _ e)
    (.logical (.premise .zero)))))
def finish (e : Proof Δ (.eq (paths t) (cons .zero x))) (l : Proof Δ (tails P x z t)) :
    Proof Δ (closed P t z) := by
  let A := holds P z t
  have h : Proof (A :: Δ) A := .logical (.premise .zero)
  have b := Route.pull P (Route.transport P (PRA.under _ e.symmEq) (.refl _) (Route.unpack P h))
  exact .impIntro (Route.pack _ (Route.transport _ (PRA.under _ e) (.refl _)
    (Route.insert _ (Route.here _ h) ((PRA.under _ l).impElim b.conjRight))))

def node (p : Term n) (hl : Proof Δ (closed P l z)) (hr : Proof Δ (closed P r z)) :
    Proof Δ (closed P (cons p (pair l r)) z) := by
  let f := PathCode.step
  let t := cons p (pair l r)
  let σ := slots t (.unary (Program.table f) t)
  have x : Proof Δ (.eq (.app (.proj 0) σ) t) := .equation (.proj 0 σ)
  have b := Route.bodyAt (p := p) (q := pair l r) x
  have left := (unaryComp .leftCode _ σ b).eqTrans (pairFields.left l r)
  have right := (unaryComp .rightCode _ σ b).eqTrans (pairFields.right l r)
  have prev := (ternaryComp .readTable _ (.proj 1) _ σ x (.equation (.proj 1 σ)) left).eqTrans
    (leftRead f p l r)
  have other := (ternaryComp .readTable _ (.proj 1) _ σ x (.equation (.proj 1 σ)) right).eqTrans
    (rightRead f p l r)
  have A := binaryComp (PathCode.extend false) _ (.zero 2) σ prev (.equation (.zero σ))
  have B := binaryComp (PathCode.extend true) _ (.zero 2) σ other (.equation (.zero σ))
  have both := binaryComp Lists.append _ _ σ A B
  have v := (mapOne .rightCode ((mapOne .pred (nodeEq (Δ := Δ) p (pair l r))).eqTrans
    (predSucc _))).eqTrans (pairFields.right _ _)
  have a : Proof Δ (.eq (Route.child (bit false) t) l) :=
    (zeroBranch _ _).eqTrans ((mapOne .leftCode v).eqTrans (pairFields.left _ _))
  have c : Proof Δ (.eq (Route.child (bit true) t) r) :=
    (succBranch _ _ _).eqTrans ((mapOne .rightCode v).eqTrans (pairFields.right _ _))
  have L := extend P false a hl
  have R := extend P true c hr
  have l' := transfer P A L
  refine finish P ((Unary.courseEq f t).eqTrans (binaryComp .nodeCode _ _ σ
    (.equation (.zero σ)) (.refl _))) ?_
  exact selectTail P (transfer P both (combine P L R))
    (selectTail P l' (selectTail P l' (selectTail P l' (selectTail P l'
      (transfer P (.equation (.zero σ)) (nil P _ _))))))

def empty (z : Term n) : Proof Δ (closed P .zero z) := by
  let f := PathCode.step
  let σ := slots (.zero (n := n)) (.unary (Program.table f) .zero)
  have x : Proof Δ (.eq (.app (.proj 0) σ) .zero) := .equation (.proj 0 σ)
  have seen {p : Program 2} (e : Proof Δ (.eq (.app p σ) .zero)) :
      Proof Δ (.eq (.app (tagP p) σ) .zero) :=
    (unaryComp .leftCode _ σ ((unaryComp .pred _ σ e).eqTrans predZero)).eqTrans leftZero
  have op := (unaryComp .leftCode _ σ ((unaryComp .rightCode _ σ (seen x)).eqTrans
    Inaccessible.Deduction.Target.rightZero)).eqTrans leftZero
  have tag := seen op
  refine finish P (x := .zero) ((Unary.courseEq f .zero).eqTrans
    (binaryComp .nodeCode _ _ σ (.equation (.zero σ)) ?_)) (nil P _ _)
  exact Route.select (j := 0) 2 tag (.refl _) (Route.select (j := 0) 1 tag (.refl _)
    (Route.select (j := 0) 3 tag (.refl _) (Route.select (j := 0) 6 tag (.refl _)
      (Route.select (j := 0) 8 tag (.refl _) (.equation (.zero σ))))))
end Lookup
end TimeTravelZF.Arithmetic.Certificate.Parameter.ScanTable.LaunchCode.ForEngine.Outer