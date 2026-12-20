import TimeTravelZF.CertificateLiftApplication

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Lifting
open Program PRLogic PRA Scan Scan.MP Assembly
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open TreeScan.Travel.Agreement hiding project
open Script.Scan (nonzeroTerm liveEq needLive needOne)
open Indexed (X W fetch scan)
open Descent (source depth room normalize give take)
open TreeScan.Travel.Inputs.Test (correct)
variable {n : Nat} {Δ : List (Formula n)} {x y z a b w m i d v : Term n}
variable {s f g : Program 2}

def payload (x : Term n) := Term.unary headP x

def headZero : Proof Δ (.eq (payload (Term.zero : Term n)) .zero) := by
  let xs : Fin 1 → Term n := Fin.cases .zero Fin.elim0
  exact (unaryComp .rightCode .pred xs predZero).eqTrans Inaccessible.Deduction.Target.rightZero

def full (h : Proof Δ (expression w (cons .one x))) :
    Proof Δ (nonzeroTerm (payload x)) := by
  let s := Expression.step
  let z := cons .one x
  have c := unaryComp headP _ (env s z w) (MP.right (sourceAt (Δ := Δ) s z w))
  exact (ensure c (appTest h)).conjLeft

def appShape (h : Proof Δ (expression w (cons .one x))) :
    Proof Δ (.eq (cons .one x)
      (appCode (.unary tailP x) (.unary tailP (payload x)) (payload (payload x)))) := by
  have p := full h
  have nz : Proof Δ (nonzeroTerm x) := by
    refine .impIntro (.impElim (PRA.under _ p) ?_)
    exact (mapOne headP (.logical (.premise .zero))).eqTrans headZero
  have split (y : Term n) (e : Proof Δ (nonzeroTerm y)) :
      Proof Δ (.eq y (cons (.unary tailP y) (payload y))) := by
    let xs : Fin 1 → Term n := Fin.cases y Fin.elim0
    exact (PairRange.nonempty e).symmEq.eqTrans
      (mapTwo .nodeCode (unaryComp .leftCode .pred xs (.refl _)).symmEq
        (unaryComp .rightCode .pred xs (.refl _)).symmEq)
  exact mapTwo .nodeCode (.refl _)
    ((split x nz).eqTrans (mapTwo .nodeCode (.refl _) (split _ p)))

def appNode (m d x : Term n) : Case m d (cons .one x) termClaim := by
  intro Γ ih
  let H := expression (room m d) (cons .one x)
  have ok : Proof (H :: Γ) H := .logical (.premise .zero)
  exact .impIntro (change (u := Shift.expr) (appShape ok) (PRA.under _ ih) ok (appCase _ _ _ _ _))

def termCases := Symbol.branch 0 (ifLt Symbol.tail W (constNat 2 1) (.zero 2))
  (Symbol.branch 1 Expression.application (.zero 2))

def termCase (m d x : Term n) : Case m d x termClaim :=
  dispatch Expression.valid Shift.expr Expression.step termCases classify
    (fun _ _ => route 0 (varCase _ _ _) (route 1 (appNode _ _ _) reject)) x

end TimeTravelZF.Arithmetic.Certificate.Lifting
