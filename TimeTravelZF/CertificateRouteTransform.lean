import TimeTravelZF.CertificateExitRestore

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.AnswerCode
open Program Stopping Coding PRLogic PRA Scan Assembly
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open Template (Row HistoryRow pairMove)
open Walk (Action)
variable {n : Nat} {Δ : List (Formula n)} {w g a b t x y p : Term n}
variable {L : HistoryInduction.Language} {f : Program 1}
set_option maxHeartbeats 2000000

namespace Route

/-- One additional number variable is in scope after the trial opens. -/
def width (trial : Bool) (w : Term n) := if trial then Term.unary .succ w else w

def prepare (trial : Bool) (a : Term n) :=
  if trial then Term.binary Shift.form a .one else a

def atAddress (trial : Bool) (t a : Term n) := instanceOf (prepare trial a) t

def atAddressOk (trial : Bool) (arg : Proof Δ (expression (width trial w) t))
    (ok : Proof Δ (well (.unary .succ w) a)) :
    Proof Δ (well (width trial w) (atAddress trial t a)) := by
  cases trial with
  | false => exact Instancing.preserves ok arg
  | true => exact Instancing.preserves (Template.underExists ok) arg

def prepareArrow (trial : Bool) (a b : Term n) :
    Proof Δ (.eq (prepare trial (arrow a b)) (arrow (prepare trial a) (prepare trial b))) := by
  cases trial with
  | false => exact .refl _
  | true => exact Action.connective .shift 2 (by decide) (by decide) .one a b

def prepareBottom (trial : Bool) :
    Proof Δ (.eq (prepare trial bottom) bottom) := by
  cases trial with
  | false => exact .refl _
  | true => exact Action.falsum .shift .one

def arrowEq (trial : Bool) (t a b : Term n) :
    Proof Δ (.eq (atAddress trial t (arrow a b))
      (arrow (atAddress trial t a) (atAddress trial t b))) := by
  have e := mapTwo Substitution.instantiate (prepareArrow (Δ := Δ) trial a b) (.refl t)
  exact e.eqTrans ((Action.instanceEq _ t).eqTrans
    ((Action.connective (.inst t) 2 (by decide) (by decide) .zero _ _).eqTrans
      (pairMove 3 (Action.instanceEq _ _).symmEq (Action.instanceEq _ _).symmEq)))

def bottomEq (trial : Bool) (t : Term n) :
    Proof Δ (.eq (atAddress trial t bottom) bottom) :=
  (mapTwo Substitution.instantiate (prepareBottom trial) (.refl t)).eqTrans
    ((Action.instanceEq _ t).eqTrans (Action.falsum (.inst t) .zero))

def clause (f : Program 1) (x u : Term n) :=
  Assembly.conj (equals (.numeral keyCode) (.unary Target.numerals (index u))) (selected f x)

def clauseOk (safe : Safe f) (w x u : Term n) :
    Proof Δ (well (.unary .succ w) (clause f x u)) :=
  andOk (equalsOk (keyOk w) (numeralOk _ _)) (selectOk safe w x)

def alternative (trial : Bool) (f : Program 1) (t x y p : Term n) :=
  atAddress trial t (clause f x (.binary (fold keyCode f) y p))

def lookup (trial : Bool) (f : Program 1) (t y p : Term n) :=
  atAddress trial t (result f y p)

def emptyEq (trial : Bool) (f : Program 1) (t p : Term n) :
    Proof Δ (.eq (lookup trial f t .zero p) bottom) := by
  have e := nilEq (Δ := Δ) f p
  have r : Proof Δ (.eq (prepare trial (result f .zero p)) (prepare trial bottom)) := by
    cases trial
    · exact e
    · exact mapTwo Shift.form e (.refl _)
  exact (mapTwo Substitution.instantiate r (.refl t)).eqTrans (bottomEq trial t)

def splitEq (trial : Bool) (f : Program 1) (t x y p : Term n) :
    Proof Δ (.eq (lookup trial f t (cons x y) p)
      (arrow (Assembly.neg (alternative trial f t x y p)) (lookup trial f t y p))) := by
  let u := Term.binary (fold keyCode f) y p
  have e := consEq (Δ := Δ) f x y p
  have r : Proof Δ (.eq (prepare trial (result f (cons x y) p)) (prepare trial (line f x u))) := by
    cases trial
    · exact e
    · exact mapTwo Shift.form e (.refl _)
  have h := arrowEq (Δ := Δ) trial t (clause f x u) bottom
  exact (mapTwo Substitution.instantiate r (.refl t)).eqTrans
    ((arrowEq trial t (Assembly.neg (clause f x u)) (result f y p)).eqTrans
      (pairMove 3 (h.eqTrans (pairMove 3 (.refl _) (bottomEq trial t))) (.refl _)))

end Route
end TimeTravelZF.Arithmetic.Certificate.AnswerCode