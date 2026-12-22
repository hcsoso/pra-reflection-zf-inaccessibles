import TimeTravelZF.CertificateSessionMinimumSeedProposalOuterRoute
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

namespace Route
variable (P : Program 2)
def entry (p d : Term n) := Formula.eq (.binary P (fst d) (follow p (snd d))) .one
def check (p r d : Term n) := Formula.conj (entry P p d) (.eq r .one)
def verify := Test.code (check P (.var (n := 3) 0) (.var 1) (.var 2))
def table := Lists.fold (constNat 1 1) (verify P)
def all (xs d : Term n) := Formula.eq (.binary (table P) xs d) .one

def allNil (d : Term n) : Proof Δ (all P .zero d) :=
  (foldNil _ _ d).eqTrans (constantAt 1 _)

theorem checkSub (x p d : Term n) :
    (check P (.var 0) (.var 1) (.var 2)).subst (Safe.args3 x p d) =
      check P x p d := by
  simp only [check,entry,follow,fst,snd,Formula.subst,Term.subst_binary,Term.subst_unary,
    Term.subst_one,Term.subst]
  rfl

def insert {xs d : Term n} (a : Proof Δ (entry P p d)) (r : Proof Δ (all P xs d)) :
    Proof Δ (all P (cons p xs) d) := by
  let s := Term.binary (table P) xs d
  have h : Proof Δ (check P p s d) := .conjIntro a r
  rw [← checkSub] at h
  exact (foldCons _ _ _ _ _).eqTrans
    ((Test.correct (Safe.args3 p s d) (.conj (.eq _ _) (.eq _ _))).give h)

def pull {xs d : Term n} (r : Proof Δ (all P (cons p xs) d)) :
    Proof Δ (.conj (entry P p d) (all P xs d)) := by
  let s := Term.binary (table P) xs d
  have h : Proof Δ (.eq (.app (verify P) (Safe.args3 p s d)) .one) :=
    (foldCons (constNat 1 1) (verify P) p xs d).symmEq.eqTrans r
  change Proof Δ (check P p s d)
  rw [← checkSub]
  exact (Test.correct _ (.conj (.eq _ _) (.eq _ _))).take h

def transport {a b c d : Term n} (l : Proof Δ (.eq a b)) (r : Proof Δ (.eq c d))
    (ok : Proof Δ (all P b d)) : Proof Δ (all P a c) :=
  (mapTwo (table P) l r).eqTrans ok

def point {z : Term n} (p t : Term n) :
    Proof Δ (.eq (.binary P (fst (pair z t)) (follow p (snd (pair z t))))
      (.binary P z (follow p t))) :=
  mapTwo P (pairFields.left _ _) (mapTwo travel (.refl _) (pairFields.right _ _))

def here {z : Term n} (h : Proof Δ (.eq (.binary P z t) .one)) :
    Proof Δ (entry P .zero (pair z t)) :=
  (point P _ _).eqTrans ((mapTwo P (.refl _) (nil _)).eqTrans h)

def catLaw : Law where
  claim l r d := Formula.imp (all P l d) (.imp (all P r d) (all P (cat l r) d))
  free _ _ _ := .imp (.eq _ _) (.imp (.eq _ _) (.eq _ _))
  subst := by
    intros
    simp only [all,cat,Formula.subst,Term.subst_binary,Term.subst_one]

def catRules : (catLaw P).Rules where
  nil _ _ := .impIntro (.impIntro (transport P (catNil _) (.refl _) (.logical (.premise .zero))))
  cons := by
    intro k Γ p l r d h
    let A := all P (cons p l) d
    let B := all P r d
    have a : Proof (B :: A :: Γ) A := .logical (.premise (.succ .zero))
    have u := pull P a
    have b := ((PRA.under B (PRA.under A h)).impElim u.conjRight).impElim (.logical (.premise .zero))
    exact .impIntro (.impIntro (transport P (catCons _ _ _) (.refl _) (insert P u.conjLeft b)))

def merge {d : Term n} (l : Proof Δ (all P p d)) (r : Proof Δ (all P q d)) :
    Proof Δ (all P (cat p q) d) :=
  (((catLaw P).prove (catRules P) p q d).impElim l).impElim r

end Route
end TimeTravelZF.Arithmetic.Certificate.Parameter.ScanTable.LaunchCode.ForEngine.Outer