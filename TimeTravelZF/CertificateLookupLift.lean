import TimeTravelZF.CertificateLookupChoice

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.AnswerCode.Route.Introduction
open Program Stopping Coding PRLogic PRA Scan Assembly
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open Template (Row pairMove)
open TreeScan.Travel (drop)
open Script.Scan (nonzeroTerm)
open Inaccessible.Deduction.Permanent.Merge.Reserve.History (numberSubst)
variable {n : Nat} {Δ : List (Formula n)} {w g a b c t x y p l d e r : Term n}
variable {f : Program 1}
set_option maxHeartbeats 2000000


def liftOne (safe : Safe f) (ctx : Proof Δ (envOk w g))
    (arg : Proof Δ (expression w t)) (p : Term n) (h : Proof Δ (.eq (drop d l) (cons x y))) :
    Row Δ w g (arrow (lookup false f t (drop (.unary .succ d) l) p)
      (lookup false f t (drop d l) p)) :=
  (skip ctx (validChoice safe arg x y p) (validLookup safe arg y p)).cast
    (pairMove 3 (move f t p (Enumeration.next h)).symmEq
      ((move f t p h).eqTrans (splitEq false f t x y p)).symmEq)

def advance (safe : Safe f) (ctx : Proof Δ (envOk w g)) (arg : Proof Δ (expression w t))
    (live : Proof Δ (nonzeroTerm (drop (.unary .succ d) l)))
    (ih : Row Δ w g (arrow (lookup false f t (drop d l) p) (lookup false f t l p))) :
    Row Δ w g (arrow (lookup false f t (drop (.unary .succ d) l) p)
      (lookup false f t l p)) := by
  have prior : Proof Δ (nonzeroTerm (drop d l)) :=
    .impIntro (.impElim (PRA.under _ live) ((dropNext d l).eqTrans
      ((popMap (.logical (.premise .zero))).eqTrans TreeScan.Env.popZero)))
  exact compose ctx (validLookup safe arg _ _) (validLookup safe arg _ _)
    (validLookup safe arg _ _) ih (liftOne safe ctx arg p (PairRange.nonempty prior).symmEq)

def start (safe : Safe f) (ctx : Proof Δ (envOk w g)) (arg : Proof Δ (expression w t))
    (l p : Term n) :
    Row Δ w g (arrow (lookup false f t (drop .zero l) p) (lookup false f t l p)) := by
  have h := validLookup safe arg l p
  exact Row.cast ⟨_,introArithmetic ctx h h (premise ctx h)⟩
    (pairMove 3 (move f t p (dropZero l)).symmEq (.refl _))

def W (e : Term n) := head e
def G (e : Term n) := head (rest e)
def T (e : Term n) := head (rest (rest e))
def L (e : Term n) := head (rest (rest (rest e)))
def seed (e : Term n) := rest (rest (rest (rest e)))
def goal (f : Program 1) (d e : Term n) :=
  arrow (lookup false f (T e) (drop d (L e)) (seed e)) (lookup false f (T e) (L e) (seed e))
def inputs (e : Term n) := Formula.conj (envOk (W e) (G e)) (expression (W e) (T e))
def active (d e : Term n) := nonzeroTerm (drop d (L e))
def initial (safe : Safe f) :
    Row [inputs (.var (n := 1) 0)] (W (.var 0)) (G (.var 0)) (goal f .zero (.var 0)) := by
  have h : Proof [inputs (.var (n := 1) 0)] (inputs (.var 0)) := .logical (.premise .zero)
  exact start safe h.conjLeft h.conjRight _ _

end TimeTravelZF.Arithmetic.Certificate.AnswerCode.Route.Introduction
