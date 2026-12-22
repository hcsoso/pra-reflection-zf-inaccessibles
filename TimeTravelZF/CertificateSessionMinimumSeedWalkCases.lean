import TimeTravelZF.CertificateSessionMinimumSeedWalkContract
set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.SeedDenotation.FormLink
open Program Stopping Coding PRLogic PRA Scan Assembly
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open TreeScan (tagTerm joinCode)
open Template (Row pairMove)
open ClaimCode.Path (fromEnv)
open ClaimCode.Path.ArithmeticRead (direct directValid)
open SourceProgram.Checked (normalized combine)
variable {n : Nat} {Δ : List (Formula n)} {w g r s u v d a b c e x y : Term n}
set_option maxHeartbeats 1600000
set_option maxRecDepth 5200

open SourceProgram (value valueOk)
open SourceProgram.Checked.AllowanceRead (target)
open TermLink (raiseMove raiseTag raisePair raiseOk standardTag standardMove)
open Bounds (inForm inAtom inTerm)
open Translation (split)
open Script.Scan (needLive)
variable {m : Term n}

open SeedDescent.DepthFold (Check Blueprint Contract four)
open TreeScan.Travel (fst snd)
open ClaimCode.Matching (numbers)
variable {p q : Term n}

namespace Task
open SeedDescent.DepthFold.Contract (clause)

def M : Term 6 := .var 0
def D : Term 6 := .var 1
def X : Term 6 := .var 2
def Y : Term 6 := .var 3
def P : Term 6 := .var 4
def Q : Term 6 := .var 5

def premises (k : Kind) (z : Term 6) (A : Formula 6) :=
  [Formula.conj (ready M) (guard k M D z),A]

def RowAt (k : Kind) (z : Term 6) (A : Formula 6) :=
  Row (premises k z A) (width M) (ctx M) (targetAt k M D z)

def certify {k : Kind} {z : Term 6} {A : Formula 6} (h : RowAt k z A) :
    Proof [] (clause A (test k) z h.code) := by
  unfold clause
  rw [atTest]
  exact .impIntro (.impIntro h.check)

def given (k : Kind) (z : Term 6) (A : Formula 6) :
    Proof (premises k z A) (Formula.conj (ready M) (guard k M D z)) :=
  .logical (.premise .zero)

def previous (k : Kind) (z : Term 6) (A : Formula 6) :
    Proof (premises k z A) A := .logical (.premise (.succ .zero))

def variableAtInput : Formula 6 := (lower (SeedDescent.room M D) (.unary .succ X))
def variableAtCase : RowAt .term (cons (.numeral 0) X) variableAtInput := by
  have h := given .term (cons (.numeral 0) X) variableAtInput
  have z := previous .term (cons (.numeral 0) X) variableAtInput
  exact TermLink.variableRow
    (fun A => TermLink.rootScope (PRA.under A h.conjLeft.conjLeft)
      (PRA.under A h.conjLeft.conjRight.conjLeft)) z

def literalInput : Formula 6 := (.eq X .zero)
def literalCase : RowAt .term (cons (.numeral 1) X) literalInput := by
  have h := given .term (cons (.numeral 1) X) literalInput
  have z := previous .term (cons (.numeral 1) X) literalInput
  have e := mapTwo .nodeCode (.refl (.one : Term 6)) z
  have ok := Bounds.transport (mapOne ArityProgram.termArity e) h.conjRight
  have l := TermLink.zeroRow (scope h.conjLeft) ok
  exact l.cast (TermLink.move _ _ _
    (raiseMove (mapTwo DenialCode.termP e.symmEq (.refl D)))
    (SourceProgram.Checked.runMove (mapTwo SourceProgram.termP e.symmEq (.refl .zero))))

def successorInput : Formula 6 := (.conj (inTerm (SeedDescent.room M D) X) ((test .term).accepts M D X P))
def successorCase : RowAt .term (cons (.numeral 2) X) successorInput := by
  have h := given .term (cons (.numeral 2) X) successorInput
  have z := previous .term (cons (.numeral 2) X) successorInput
  exact TermLink.succRow (scope h.conjLeft) h.conjRight
    (obtainRow z.conjRight h.conjLeft z.conjLeft)

def plusInput : Formula 6 := (.conj (inTerm (SeedDescent.room M D) X) (.conj (inTerm (SeedDescent.room M D) Y)
      (.conj ((test .term).accepts M D X P) ((test .term).accepts M D Y Q))))
def plusCase : RowAt .term (split (.numeral 3) X Y) plusInput := by
  have h := given .term (split (.numeral 3) X Y) plusInput
  have z := previous .term (split (.numeral 3) X Y) plusInput
  exact TermLink.addRow (scope h.conjLeft) h.conjRight
    (obtainRow z.conjRight.conjRight.conjLeft h.conjLeft z.conjLeft)
    (obtainRow z.conjRight.conjRight.conjRight h.conjLeft z.conjRight.conjLeft)

def timesInput : Formula 6 := (.conj (inTerm (SeedDescent.room M D) X) (.conj (inTerm (SeedDescent.room M D) Y)
      (.conj ((test .term).accepts M D X P) ((test .term).accepts M D Y Q))))
def timesCase : RowAt .term (split (.numeral 4) X Y) timesInput := by
  have h := given .term (split (.numeral 4) X Y) timesInput
  have z := previous .term (split (.numeral 4) X Y) timesInput
  exact TermLink.mulRow (scope h.conjLeft) h.conjRight
    (obtainRow z.conjRight.conjRight.conjLeft h.conjLeft z.conjLeft)
    (obtainRow z.conjRight.conjRight.conjRight h.conjLeft z.conjRight.conjLeft)

def sameInput : Formula 6 := (.conj (inTerm (SeedDescent.room M D) X) (.conj (inTerm (SeedDescent.room M D) Y)
      (.conj ((test .term).accepts M D X P) ((test .term).accepts M D Y Q))))
def sameCase : RowAt .atom (split (.numeral 0) X Y) sameInput := by
  have h := given .atom (split (.numeral 0) X Y) sameInput
  have z := previous .atom (split (.numeral 0) X Y) sameInput
  exact sameStep (inputs h.conjLeft D) h.conjRight
    (obtainRow z.conjRight.conjRight.conjLeft h.conjLeft z.conjLeft)
    (obtainRow z.conjRight.conjRight.conjRight h.conjLeft z.conjRight.conjLeft)

def lessInput : Formula 6 := (.conj (inTerm (SeedDescent.room M D) X) (.conj (inTerm (SeedDescent.room M D) Y)
      (.conj ((test .term).accepts M D X P) ((test .term).accepts M D Y Q))))
def lessCase : RowAt .atom (split (.numeral 1) X Y) lessInput := by
  have h := given .atom (split (.numeral 1) X Y) lessInput
  have z := previous .atom (split (.numeral 1) X Y) lessInput
  exact lessStep (inputs h.conjLeft D) h.conjRight
    (obtainRow z.conjRight.conjRight.conjLeft h.conjLeft z.conjLeft)
    (obtainRow z.conjRight.conjRight.conjRight h.conjLeft z.conjRight.conjLeft)

def atomicInput : Formula 6 := (.conj (inAtom (SeedDescent.room M D) X) ((test .atom).accepts M D X P))
def atomicCase : RowAt .form (cons (.numeral 0) X) atomicInput := by
  have h := given .form (cons (.numeral 0) X) atomicInput
  have z := previous .form (cons (.numeral 0) X) atomicInput
  exact obtainRow (k := .atom) (x := X) z.conjRight h.conjLeft h.conjRight

def negativeInput : Formula 6 := (.conj (inForm (SeedDescent.room M D) X) ((test .form).accepts M D X P))
def negativeCase : RowAt .form (cons (.numeral 1) X) negativeInput := by
  have h := given .form (cons (.numeral 1) X) negativeInput
  have z := previous .form (cons (.numeral 1) X) negativeInput
  exact negStep (inputs h.conjLeft D) h.conjRight (obtainRow z.conjRight h.conjLeft z.conjLeft)

def bothAtInput : Formula 6 := (.conj (inForm (SeedDescent.room M D) X) (.conj (inForm (SeedDescent.room M D) Y)
      (.conj ((test .form).accepts M D X P) ((test .form).accepts M D Y Q))))
def bothAtCase : RowAt .form (split (.numeral 2) X Y) bothAtInput := by
  have h := given .form (split (.numeral 2) X Y) bothAtInput
  have z := previous .form (split (.numeral 2) X Y) bothAtInput
  exact andStep (inputs h.conjLeft D) h.conjRight
    (obtainRow z.conjRight.conjRight.conjLeft h.conjLeft z.conjLeft)
    (obtainRow z.conjRight.conjRight.conjRight h.conjLeft z.conjRight.conjLeft)

def existsAtInput : Formula 6 := (.conj (inForm (SeedDescent.room M (.unary .succ D)) X) ((test .form).accepts M (.unary .succ D) X P))
def existsAtCase : RowAt .form (cons (.numeral 3) X) existsAtInput := by
  have h := given .form (cons (.numeral 3) X) existsAtInput
  have z := previous .form (cons (.numeral 3) X) existsAtInput
  exact bindStep (inputs h.conjLeft D) h.conjRight (obtainRow z.conjRight h.conjLeft z.conjLeft)

def blueprint : Blueprint where
  variableAt := variableAtCase.code
  literal := literalCase.code
  successor := successorCase.code
  plus := plusCase.code
  times := timesCase.code
  same := sameCase.code
  less := lessCase.code
  atomic := atomicCase.code
  negative := negativeCase.code
  bothAt := bothAtCase.code
  existsAt := existsAtCase.code

def casesProof : contract.Cases blueprint where
  variableAt := certify variableAtCase
  literal := certify literalCase
  successor := certify successorCase
  plus := certify plusCase
  times := certify timesCase
  same := certify sameCase
  less := certify lessCase
  atomic := certify atomicCase
  negative := certify negativeCase
  bothAt := certify bothAtCase
  existsAt := certify existsAtCase

end Task
end TimeTravelZF.Arithmetic.Certificate.SeedDenotation.FormLink
