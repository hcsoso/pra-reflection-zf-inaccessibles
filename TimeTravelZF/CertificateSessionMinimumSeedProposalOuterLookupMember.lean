import TimeTravelZF.CertificateSessionMinimumSeedProposalOuterLookupLoop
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

def filterLaw : Law where
  claim xs d t := Formula.imp (Formula.eq (.binary P (fst d) (snd d)) .one).neg
    (.imp (Route.all P xs (pair (fst d) t)) (Route.all different xs (pair (snd d) t)))
  free _ _ _ := .imp (.imp (.eq _ _) .falsum) (.imp (.eq _ _) (.eq _ _))
  subst := by
    intros
    simp only [Formula.neg,Route.all,pair,fst,snd,Formula.subst,Term.subst_binary,
      Term.subst_unary,Term.subst_one]

def filterRules : (filterLaw P).Rules where
  nil _ _ := .impIntro (.impIntro (Route.allNil _ _))
  cons := by
    intro j Γ p xs d t ih
    let A := (Formula.eq (.binary P (fst d) (snd d)) .one).neg
    let B := Route.all P (cons p xs) (pair (fst d) t)
    have a : Proof (B :: A :: Γ) A := .logical (.premise (.succ .zero))
    have h := Route.pull P (p := p) (xs := xs) (d := pair (fst d) t)
      (Δ := B :: A :: Γ) (.logical (.premise .zero))
    have k := ((PRA.under B (PRA.under A ih)).impElim a).impElim h.conjRight
    have e := (Route.point P (z := fst d) p t).symmEq.eqTrans h.conjLeft
    refine .impIntro (.impIntro (Route.insert _ ?_ k))
    refine (Route.point _ _ _).eqTrans (unequal (.impIntro ?_))
    exact (PRA.under _ a).impElim ((mapTwo P (.refl _) (.logical (.premise .zero))).eqTrans
      (PRA.under _ e))

def atMember (h : Proof Δ (holds P z t)) (a : Proof Δ (occurs (paths t) t x)) :
    Proof Δ (.eq (.binary P z x) .one) := by
  let A := (Formula.eq (.binary P z x) .one).neg
  have l := pairFields.left (Γ := A :: Δ) z x
  have r := pairFields.right (Γ := A :: Δ) z x
  have f := (filterLaw P).prove (filterRules P) (paths t) (pair z x) t (Δ := A :: Δ)
  have q := Route.transport P (.refl _) (mapTwo .pairCode l (.refl t))
    (PRA.under A (Route.unpack P h))
  refine .impElim (.peirce (B := .falsum)) (.impIntro (.absurd ((PRA.under A a).impElim ?_)))
  refine Route.transport _ (.refl _) (mapTwo .pairCode r.symmEq (.refl t)) ((f.impElim ?_).impElim q)
  exact .impIntro (.impElim (.logical (.premise (.succ .zero)))
    ((PRA.under _ (mapTwo P l r).symmEq).eqTrans (.logical (.premise .zero))))

def atItem (lt : Proof Δ (lower (size (paths t)) (.unary .succ i))) :
    Proof Δ (occurs (paths t) t (follow (item i (paths t)) t)) := by
  refine .impIntro ?_
  exact (unequalAt (Route.atIndex different (.logical (.premise .zero)) (PRA.under _ lt))).impElim
    (.refl _)

def splitLaw : Law where
  claim l r d := Formula.imp (Route.all P (cat l r) d) (.conj (Route.all P l d) (Route.all P r d))
  free _ _ _ := .imp (.eq _ _) (.conj (.eq _ _) (.eq _ _))
  subst := by
    intros
    simp only [Route.all,cat,Formula.subst,Term.subst_binary,Term.subst_one]

def splitRules : (splitLaw P).Rules where
  nil _ _ := .impIntro (.conjIntro (Route.allNil _ _)
    (Route.transport P (catNil _).symmEq (.refl _) (.logical (.premise .zero))))
  cons := by
    intro j Γ p l r d ih
    let A := Route.all P (cat (cons p l) r) d
    have h : Proof (A :: Γ) A := .logical (.premise .zero)
    have k := Route.pull P (Route.transport P (catCons _ _ _).symmEq (.refl _) h)
    have q := (PRA.under A ih).impElim k.conjRight
    exact .impIntro (.conjIntro (Route.insert _ k.conjLeft q.conjLeft) q.conjRight)
def split (h : Proof Δ (Route.all P (cat l r) d)) :
    Proof Δ (.conj (Route.all P l d) (Route.all P r d)) :=
  ((splitLaw P).prove (splitRules P) l r d).impElim h

def shrinkLaw (b : Bool) : Law where
  claim xs z t := Formula.imp (Route.all P (add b xs) (pair z t))
    (Route.all P xs (pair z (child (bit b) t)))
  free _ _ _ := .imp (.eq _ _) (.eq _ _)
  subst := by
    intros
    simp only [Route.all,pair,Route.child,bit,Route.add,TreeScan.lhs,TreeScan.rhs,Script.Scan.tl,
      Formula.subst,Term.subst_binary,Term.subst_ternary,Term.subst_unary,Term.subst_one,
      Term.subst_zero,numberSubst]

def shrinkRules (b : Bool) : (shrinkLaw P b).Rules where
  nil _ _ := .impIntro (Route.allNil _ _)
  cons := by
    intro j Γ p l z t h
    let A := Route.all P (add b (cons p l)) (pair z t)
    have a : Proof (A :: Γ) A := .logical (.premise .zero)
    have u := Route.pull P (Route.transport P (Route.addCons _ _ _).symmEq (.refl _) a)
    have tail := (PRA.under A h).impElim u.conjRight
    have v := (Route.point P (z := z) _ t).symmEq.eqTrans u.conjLeft
    have head := (Route.point P (z := z) p (child (bit b) t)).eqTrans
      ((mapTwo P (.refl _) (Route.snoc b p t).symmEq).eqTrans v)
    exact .impIntro (Route.insert P head tail)

def shrink (b : Bool) (e : Proof Δ (.eq (child (bit b) t) y))
    (a : Proof Δ (Route.all P (add b p) (pair z t))) :
    Proof Δ (Route.all P p (pair z y)) :=
  Route.transport P (.refl _) (mapTwo .pairCode (.refl _) e.symmEq)
    (((shrinkLaw P b).prove (shrinkRules P b) p z t).impElim a)
end Lookup
end TimeTravelZF.Arithmetic.Certificate.Parameter.ScanTable.LaunchCode.ForEngine.Outer