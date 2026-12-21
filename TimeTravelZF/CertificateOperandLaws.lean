import TimeTravelZF.CertificateOperandTerms

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.ClaimCode
open Program Stopping Coding PRLogic PRA Scan Scan.MP Assembly
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open Inaccessible.Induction
open Indexed (W X fetch scan atKey evalScan)
open Target (choice choose previous previousL previousR cEq wrapEq pairEq)
variable {n : Nat} {Δ : List (Formula n)} {w x y a b d i : Term n}

namespace Operand
open Template (Row)
open TreeScan.Travel.Inputs (Test.termEq)
open Inaccessible.Deduction.Permanent.Merge.Reserve.History (numberSubst)
variable {g p j k : Term n}
set_option maxHeartbeats 1500000


open TreeScan (tagTerm joinCode)
open TreeScan.Library.Eval (atCode)
open TreeScan
open TreeScan.Library
open Path (component componentOk unary fromEnv)
open Path.ArithmeticRead (directValid)
open SourceProgram.Checked (quotedTerm quotedPair quotedOk normalized runOk)
open Script.Scan (needLive nonzeroTerm liveEq)
open ArityProgram (termArity)
open Bounds (inTerm)
open Translation (split)
open Walk (Action)
open Template (pairMove)
variable {f t u v z : Term n}

def variableLaw : Proof (n := 4) []
    (.imp (.eq (.var 0) (tagTerm 0 (.var 1))) (.imp (.eq (Env.get (.var 2) (.var 1)) (.var 3))
      (.eq (atCode (.var 0) (.var 2)) (.var 3)))) :=
  .impIntro (.impIntro ((mapTwo numberValue (.logical (.premise (.succ .zero))) (.refl _)).eqTrans
    ((Eval.variableEq _ _).eqTrans (.logical (.premise .zero)))))

def zeroLaw : Proof (n := 3) []
    (.imp (.eq (.var 0) (tagTerm 1 (.var 1))) (.eq (atCode (.var 0) (.var 2)) .zero)) :=
  .impIntro ((mapTwo numberValue (.logical (.premise .zero)) (.refl _)).eqTrans (Eval.zeroEq _ _))

def successorLaw : Proof (n := 4) []
    (.imp (.eq (.var 0) (tagTerm 2 (.var 1))) (.imp (.eq (atCode (.var 1) (.var 2)) (.var 3))
      (.eq (atCode (.var 0) (.var 2)) (.unary .succ (.var 3))))) :=
  .impIntro (.impIntro ((mapTwo numberValue (.logical (.premise (.succ .zero))) (.refl _)).eqTrans
    ((Eval.succEq _ _).eqTrans (mapOne .succ (.logical (.premise .zero))))))

def binaryLaw (j : Nat) (op : Program 2) : Formula 6 :=
  .imp (.eq (.var 0) (joinCode j (.var 1) (.var 2)))
    (.imp (.eq (atCode (.var 1) (.var 3)) (.var 4))
      (.imp (.eq (atCode (.var 2) (.var 3)) (.var 5))
        (.eq (atCode (.var 0) (.var 3)) (.binary op (.var 4) (.var 5)))))

def binaryProof (j : Nat) (op : Program 2)
    (law : ∀ {Γ : List (Formula 6)} (a b w : Term 6), Proof Γ
      (.eq (atCode (joinCode j a b) w) (.binary op (atCode a w) (atCode b w)))) :
    Proof [] (binaryLaw j op) :=
  .impIntro (.impIntro (.impIntro
    ((mapTwo numberValue (.logical (.premise (.succ (.succ .zero)))) (.refl _)).eqTrans
      ((law _ _ _).eqTrans (mapTwo op (.logical (.premise (.succ .zero)))
        (.logical (.premise .zero)))))))

def addLaw : Proof [] (binaryLaw 3 .add) := binaryProof 3 .add Eval.addEq
def mulLaw : Proof [] (binaryLaw 4 .mul) := binaryProof 4 .mul Eval.mulEq

end Operand
end TimeTravelZF.Arithmetic.Certificate.ClaimCode