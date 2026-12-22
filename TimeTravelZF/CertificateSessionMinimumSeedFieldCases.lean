import TimeTravelZF.CertificateSessionMinimumSeedFieldContract
set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.SeedDenotation.FieldWidth
open Program PRLogic PRA Scan Assembly
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open Script.Scan TreeScan Lowering
open TreeScan.Travel.Agreement.ObjectWalk (DiagonalRead.accepts)
open Template (Row pairMove)
open ClaimCode.Path (fromEnv)
open ClaimCode.Path.ArithmeticRead (direct directValid)
variable {n : Nat} {Δ : List (Formula n)} {a b c e x y u v d r s t f g w m : Term n}
set_option maxHeartbeats 140000

open Translation (split)
open Bounds (inTerm inAtom inForm)
open Descent (room)
open TermLink (standardTag binMove)
open SeedDescent.DepthFold (Check Blueprint Contract)

open TreeScan.Travel (fst snd)
variable {p : Term n}

open SeedDescent.DepthFold.Contract (clause)

def M : Term 6 := .var 0
def D : Term 6 := .var 1
def X : Term 6 := .var 2
def Y : Term 6 := .var 3
def P : Term 6 := .var 4
def Q : Term 6 := .var 5

def RowAt (k : Bool) (z : Term 6) (A : Formula 6) :=
  Row [ready M,A] (.unary .succ (fst M)) (ctx M) (goal (root M) (arg M) D (atNode k z))

def certify {k : Bool} {z : Term 6} {A : Formula 6} (h : RowAt k z A) :
    Proof [] (clause A (test k) z h.code) := by
  unfold clause
  rw [atTest]
  exact .impIntro (.impIntro h.check)

def given (_ : Bool) (_ : Term 6) (A : Formula 6) :
    Proof [ready M,A] (ready M) := .logical (.premise .zero)

def previous (_ : Bool) (_ : Term 6) (A : Formula 6) :
    Proof [ready M,A] A := .logical (.premise (.succ .zero))

def sameInput : Formula 6 := (.conj (inTerm (SeedDescent.room M D) X) (.conj (inTerm (SeedDescent.room M D) Y)
      (.conj (skipTerm.accepts M D X P) (skipTerm.accepts M D Y Q))))
def sameCase : RowAt true (split (.numeral 0) X Y) sameInput := by
  have h := given true (split (.numeral 0) X Y) sameInput
  have z := previous true (split (.numeral 0) X Y) sameInput
  exact sameStep (inputs h) z.conjLeft z.conjRight.conjLeft

def lessInput : Formula 6 := (.conj (inTerm (SeedDescent.room M D) X) (.conj (inTerm (SeedDescent.room M D) Y)
      (.conj (skipTerm.accepts M D X P) (skipTerm.accepts M D Y Q))))
def lessCase : RowAt true (split (.numeral 1) X Y) lessInput := by
  have h := given true (split (.numeral 1) X Y) lessInput
  have z := previous true (split (.numeral 1) X Y) lessInput
  exact lessStep (inputs h) z.conjLeft z.conjRight.conjLeft

def atomicInput : Formula 6 := (.conj (inAtom (SeedDescent.room M D) X) ((test true).accepts M D X P))
def atomicCase : RowAt false (cons (.numeral 0) X) atomicInput := by
  have h := given false (cons (.numeral 0) X) atomicInput
  have z := previous false (cons (.numeral 0) X) atomicInput
  exact obtainRow (k := true) (x := X) z.conjRight h

def negativeInput : Formula 6 := (.conj (inForm (SeedDescent.room M D) X) ((test false).accepts M D X P))
def negativeCase : RowAt false (cons (.numeral 1) X) negativeInput := by
  have h := given false (cons (.numeral 1) X) negativeInput
  have z := previous false (cons (.numeral 1) X) negativeInput
  exact negStep (inputs h) z.conjLeft (obtainRow (k := false) z.conjRight h)

def bothAtInput : Formula 6 := (.conj (inForm (SeedDescent.room M D) X) (.conj (inForm (SeedDescent.room M D) Y)
      (.conj ((test false).accepts M D X P) ((test false).accepts M D Y Q))))
def bothAtCase : RowAt false (split (.numeral 2) X Y) bothAtInput := by
  have h := given false (split (.numeral 2) X Y) bothAtInput
  have z := previous false (split (.numeral 2) X Y) bothAtInput
  exact andStep (inputs h) z.conjLeft z.conjRight.conjLeft
    (obtainRow (k := false) z.conjRight.conjRight.conjLeft h)
    (obtainRow (k := false) z.conjRight.conjRight.conjRight h)

def existsAtInput : Formula 6 := (.conj (inForm (SeedDescent.room M (.unary .succ D)) X) ((test false).accepts M (.unary .succ D) X P))
def existsAtCase : RowAt false (cons (.numeral 3) X) existsAtInput := by
  have h := given false (cons (.numeral 3) X) existsAtInput
  have z := previous false (cons (.numeral 3) X) existsAtInput
  exact exStep (inputs h) z.conjLeft (obtainRow (k := false) z.conjRight h)

def blueprint : Blueprint where
  variableAt := .zero
  literal := .zero
  successor := .zero
  plus := .zero
  times := .zero
  same := sameCase.code
  less := lessCase.code
  atomic := atomicCase.code
  negative := negativeCase.code
  bothAt := bothAtCase.code
  existsAt := existsAtCase.code

def casesProof : contract.Cases blueprint where
  variableAt := .impIntro (.refl M)
  literal := .impIntro (.refl M)
  successor := .impIntro (.refl M)
  plus := .impIntro (.refl M)
  times := .impIntro (.refl M)
  same := certify sameCase
  less := certify lessCase
  atomic := certify atomicCase
  negative := certify negativeCase
  bothAt := certify bothAtCase
  existsAt := certify existsAtCase

end TimeTravelZF.Arithmetic.Certificate.SeedDenotation.FieldWidth
