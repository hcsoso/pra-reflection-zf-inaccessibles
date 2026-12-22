import TimeTravelZF.CertificateSessionMinimumSeedProposalOuterAll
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
def growLaw (b : Bool) : Law where
  claim xs z t := Formula.imp (all P xs (pair z (child (bit b) t)))
    (all P (add b xs) (pair z t))
  free _ _ _ := .imp (.eq _ _) (.eq _ _)
  subst := by
    intros
    simp only [all,pair,child,bit,add,TreeScan.lhs,TreeScan.rhs,Script.Scan.tl,
      Formula.subst,Term.subst_binary,Term.subst_ternary,Term.subst_unary,Term.subst_one,
      Term.subst_zero,numberSubst]

def growRules (b : Bool) : (growLaw P b).Rules where
  nil _ _ := .impIntro (transport P (addNil _) (.refl _) (allNil P _))
  cons := by
    intro k Γ p l z t h
    let A := all P (cons p l) (pair z (child (bit b) t))
    have a : Proof (A :: Γ) A := .logical (.premise .zero)
    have u := pull P a
    have tail := (PRA.under A h).impElim u.conjRight
    have v := (point P (Δ := A :: Γ) (z := z) p (child (bit b) t)).symmEq.eqTrans u.conjLeft
    have head := (point P (z := z) (cat p (singleton b)) t).eqTrans
      ((mapTwo P (.refl _) (snoc b p t)).eqTrans v)
    exact .impIntro (transport P (addCons _ _ _) (.refl _) (insert P head tail))

def grow (b : Bool) {xs z y : Term n} (e : Proof Δ (.eq (child (bit b) t) y))
    (a : Proof Δ (all P xs (pair z y))) :
    Proof Δ (all P (add b xs) (pair z t)) :=
  ((growLaw P b).prove (growRules P b) xs z t).impElim
    (transport P (.refl _) (mapTwo .pairCode (.refl _) e) a)

variable {d : Term n}
def keep (h : Proof Δ (all P t d)) (le : Proof Δ (lower (size t) i)) :
    Proof Δ (all P (post i t) d) := by
  let A := Formula.imp (all P (rise t) (rise d)) (.imp (lower (size (rise t)) (.var 0))
    (all P (post (.var 0) (rise t)) (rise d)))
  have full : Proof Δ (.all A) := by
    refine .induction A (.imp (.eq _ _) (.imp (.eq _ _) (.eq _ _))) ?_ ?_
    · simp only [A,all,post,Formula.instantiate,Formula.subst,lower,size,Term.subst_binary,Term.subst_unary,
        Term.subst_one,dropRise,Term.subst,Fin.cases_zero]
      exact .impIntro (.impIntro (transport P (suffixZero _) (.refl _)
        (.logical (.premise (.succ .zero)))))
    · simp only [A,all,post,atSuccessor,Formula.subst,lower,size,Term.subst_binary,Term.subst_unary,
        Term.subst_one,stepRise,Term.subst,Fin.cases_zero]
      let B := all P (rise t) (rise d)
      let C := lower (size (rise t)) (.unary .succ (.var 0))
      let Γ := C :: B :: A :: Δ.map Formula.weaken
      have a : Proof Γ A := .logical (.premise (.succ (.succ .zero)))
      have b : Proof Γ B := .logical (.premise (.succ .zero))
      have c : Proof Γ C := .logical (.premise .zero)
      have u := (a.impElim b).impElim (withinPrev c)
      have e := splitPost c (cursor (withinPrev c))
      have tail := (pull P (transport P e.symmEq (.refl _) u)).conjRight
      exact .impIntro (.impIntro (.impIntro
        (transport P (suffixNext (i := .var 0) (g := rise t) e) (.refl _) tail)))
  have out := Proof.allElim i full
  simp only [A,all,post,Formula.instantiate,Formula.subst,lower,size,Term.subst_binary,Term.subst_unary,
    Term.subst_one,dropRise,Term.subst,Fin.cases_zero] at out
  exact (out.impElim h).impElim le

def atIndex {z y : Term n} (h : Proof Δ (all P t (pair z y))) (lt : Proof Δ (lower (size t) (.unary .succ i))) :
    Proof Δ (.eq (.binary P z (follow (item i t) y)) .one) := by
  have a := keep P h (withinPrev (reverseBound lt))
  have v := (pull P (transport P (stageNext lt).symmEq (.refl _) a)).conjLeft
  exact (point P _ _).symmEq.eqTrans v

end Route
end TimeTravelZF.Arithmetic.Certificate.Parameter.ScanTable.LaunchCode.ForEngine.Outer