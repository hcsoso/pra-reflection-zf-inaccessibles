import TimeTravelZF.CertificateObjectRoot

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.AddressCode
open Program Stopping Coding PRLogic PRA Scan Scan.MP Assembly
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open Inaccessible.Induction
open Indexed (W X fetch scan atKey evalScan)
open Target (choice choose previous previousL previousR cEq wrapEq pairEq)
variable {n : Nat} {Δ : List (Formula n)} {w x y : Term n}

open Inaccessible.Induction.Transfer TreeScan
open TreeScan.Library.Encode (val)
open Source.Quote (form lit num mk)
open SourceProgram (P)
open Pattern (eval)
variable {m : Nat}
open SourceProgram (tagged taggedEq paired pairedEq tagCode pairCodeOf tagEq mkEq literal literalEq)
open Aux ZF.Bisimulation
open Script.Counter (matrixCode block bindRev omegaCode)
def stepFor (p : P) : P :=
  let fields := paired (literal.apply₁ Target.l) (literal.apply₁ Target.r)
  let index := literal.apply₁ Target.raw
  let row := paired (p.apply₂ Target.l W) (literal.apply₁ Target.r)
  let nums := paired (p.apply₂ Target.l W) (p.apply₂ Target.r W)
  let child := fetch Target.raw W
  let both := paired (fetch Target.l W) (fetch Target.r W)
  choose 0 (tagged 0 fields) (
    choose 1 (tagged 1 fields) (
    choose 2 (tagged 2 fields) (
    choose 3 (tagged 3 index) (
    choose 4 (tagged 4 index) (
    choose 5 (tagged 5 row) (
    choose 6 (tagged 6 nums) (
    choose 7 (tagged 7 nums) (
    choose 8 (tagged 8 child) (
    choose 9 (tagged 9 both) (
    choose 10 (tagged 10 child) (
    tagged 11 child)))))))))))
def step := stepFor SourceProgram.termP
def formulaP := scan step
def FCode (x d : Nat) := atKey step x d

theorem nodeFor (p : P) (j x d : Nat) :
    atKey (stepFor p) (node j x) d =
      let z := pairCodeOf (program (lit (unpair x).1)) (program (lit (unpair x).2))
      let y := pairCodeOf (p.eval (two (unpair x).1 d)) (p.eval (two (unpair x).2 d))
      if j = 0 then tagCode 0 (z)
      else if j = 1 then tagCode 1 (z)
      else if j = 2 then tagCode 2 (z)
      else if j = 3 then tagCode 3 (program (lit x))
      else if j = 4 then tagCode 4 (program (lit x))
      else if j = 5 then tagCode 5 (pairCodeOf (p.eval (two (unpair x).1 d)) (program (lit (unpair x).2)))
      else if j = 6 then tagCode 6 (y)
      else if j = 7 then tagCode 7 (y)
      else if j = 8 then tagCode 8 (atKey (stepFor p) x d)
      else if j = 9 then tagCode 9 (pairCodeOf (atKey (stepFor p) (unpair x).1 d) (atKey (stepFor p) (unpair x).2 d))
      else if j = 10 then tagCode 10 (atKey (stepFor p) x d)
      else tagCode 11 (atKey (stepFor p) x d) := by
  obtain ⟨a,b,rfl⟩ : ∃ a b, x = Coding.pair a b := ⟨_,_,(pair_unpair _).symm⟩
  rw [evalScan]
  change (choose 0 _ (choose 1 _ (choose 2 _ (choose 3 _ (choose 4 _ (choose 5 _ (choose 6 _ (choose 7 _ (choose 8 _ (choose 9 _ (choose 10 _ (_)))))))))))).eval (Indexed.env (stepFor p) _ _) = _
  simp only [choice,taggedEq,pairedEq,app₂,app₁,Target.rawAt,Target.leftAt,Target.rightAt,
    Indexed.width,previous,previousL,previousR,unpair_pair,literalEq]


theorem termValue (a : Num) :
    SourceProgram.termP.eval (two a.code 0) = program (num a) := by
  have e := SourceProgram.termEq a
  rw [AuxCode.unchanged] at e
  exact e

theorem formEq (A : F) : atKey (stepFor SourceProgram.termP) (formulaCode A) 0 =
    program (form A) := by
  induction A <;>
    simp [formulaCode,nodeFor,unpair_pair,termValue,SourceProgram.mkEq,SourceProgram.tagEq, *] <;>
    rfl

def quote := formulaP.apply₂ (.proj 0 : Program 1) (.zero 1)
theorem quoteEq (A : F) :
    quote.eval (Fin.cases (formulaCode A) Fin.elim0) = program (form A) :=
  (SourceProgram.rootEval _ _).trans (formEq A)

end TimeTravelZF.Arithmetic.Certificate.AddressCode