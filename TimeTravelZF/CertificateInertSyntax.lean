import TimeTravelZF.CertificateInertFormula

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Inert
open Program PRLogic PRA Scan Scan.MP Assembly
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open TreeScan.Travel.Agreement hiding project
open Script.Scan (nonzeroTerm liveEq needLive needOne)
open Indexed (X W fetch scan)
open Descent (source depth room normalize give take)
open TreeScan.Travel.Inputs.Test (correct)
variable {n : Nat} {Δ : List (Formula n)} {x y z a b w m i d v : Term n}
variable {s f g : Program 2}

open Lifting (open4 open5 openForm)


open Walk (Action)

def fixedForm (r : Action n) (h : Proof Δ (well d x)) :
    Proof Δ (.eq (r.form d x) x) := by
  cases r with
  | shift => exact (run false (localStep false) .zero d x).conjRight.conjRight.impElim h
  | inst t => exact (run true (localStep true) t d x).conjRight.conjRight.impElim h

def fixedTerm (r : Action n) (h : Proof Δ (expression d x)) :
    Proof Δ (.eq (r.term d x) x) := by
  cases r with
  | shift => exact (run false (localStep false) .zero d x).conjLeft.impElim h
  | inst t => exact (run true (localStep true) t d x).conjLeft.impElim h

/-- Opening a one-variable formula at the variable itself is literal equality
of syntax. The width hypothesis excludes variables that could drop an index. -/
def self (h : Proof Δ (well .one x)) :
    Proof Δ (.eq (instanceOf x Recover.fresh) x) :=
  (mapTwo Substitution.instantiate (fixedForm .shift h).symmEq (.refl _)).eqTrans
    (Recover.repack h)

end TimeTravelZF.Arithmetic.Certificate.Inert