import TimeTravelZF.CertificateLookupNumber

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


open Plan (catalogue initialSeed)
open Service (keyLine keyAddress)
open Enumeration (expand localPair)
open Bounds (inForm)
def label (d : Term n) := Term.binary .add (.numeral 10) d

def keyEq (t i : Term n) :
    Proof Δ (.eq (atAddress false t (equals (.numeral keyCode) (.unary Target.numerals i)))
      (keyLine t i)) :=
  (keyAddress false t i).eqTrans (pairMove 1 (Service.keyMove (Walk.raisedZero t)) (.refl _))

def selectedZero (f : Program 1) (x : Term n) :
    Proof Δ (.eq (selected f (cons .zero x)) (.unary f x)) :=
  (mapThree .ifZero (pairFields.tailNode .zero x)
    (mapOne f (pairFields.headNode .zero x)) (.refl bottom)).eqTrans (zeroBranch _ _)

def identify (f : Program 1) (t : Term n)
    (h : Proof Δ (.eq (drop d (catalogue a)) (cons (cons .zero x) y))) :
    Proof Δ (.eq (alternative false f t (cons .zero x) y (initialSeed a))
      (Assembly.conj (keyLine t (label d)) (instanceOf (.unary f x) t))) :=
  (Plan.addressMove false t (pairMove 2
    (pairMove 1 (.refl (.numeral keyCode)) (mapOne Target.numerals (numbering f h)))
    (selectedZero f x))).eqTrans
      ((Plan.pairEq false t _ _).eqTrans (pairMove 2 (keyEq t _) (.refl _)))

def introduce (safe : Safe f) (ctx : Proof Δ (envOk w g)) (arg : Proof Δ (expression w t))
    (pos : Proof Δ (Enumeration.position (catalogue a) d x)) (ok : Proof Δ (inForm b x))
    (key : Row Δ w g (keyLine t (label (.unary .succ d))))
    (claim : Row Δ w g (instanceOf (.unary f x) t)) :
    Row Δ w g (instanceOf (.unary (answers f) a) t) := by
  have h := Enumeration.next (expand pos (localPair ok))
  have k := Translation.moveWell (keyEq (Δ := Δ) t (label (.unary .succ d))).symmEq
    (atAddressOk false arg (equalsOk (keyOk w) (numeralOk _ _)))
  have c := Instancing.preserves (safe w x) arg
  have pair := Row.cast ⟨_,pairRow ctx k c key.check claim.check⟩ (identify f t h).symmEq
  exact (select safe ctx arg h pair).cast (Plan.addressMove false t (Plan.unfoldAnswers f a)).symmEq

end TimeTravelZF.Arithmetic.Certificate.AnswerCode.Route.Introduction
