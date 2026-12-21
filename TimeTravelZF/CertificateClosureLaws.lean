import TimeTravelZF.CertificateClosureTerms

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

namespace Closure
open TreeScan.Library.Partial (protectSlot zeroSlot)
open TreeScan.Library.Partial.Walk (code)
open TreeScan.Travel.Agreement.ProofTree.Depth.Truth (fact holds cmp)

def unaryLaw (j : Nat) : Formula 3 :=
  .imp (.eq (.var 0) (tagTerm j (.var 1))) (known (.var 0) (.var 2))

def varLaw : Proof [] (unaryLaw 0) :=
  .impIntro (change (.logical (.premise .zero)) (slot _ _))

def zeroLaw : Proof [] (unaryLaw 1) :=
  .impIntro (change (.logical (.premise .zero)) (literal _ _))

def succLaw : Proof (n := 3) [] (.imp (.eq (.var 0) (tagTerm 2 (.var 1)))
    (.imp (known (.var 1) (.var 2)) (known (.var 0) (.var 2)))) :=
  .impIntro (.impIntro (change (.logical (.premise (.succ .zero))) (succ (.logical (.premise .zero)))))

def binaryLaw (j : Nat) : Formula 4 :=
  .imp (.eq (.var 0) (joinCode j (.var 1) (.var 2))) (.imp (known (.var 1) (.var 3))
    (.imp (known (.var 2) (.var 3)) (known (.var 0) (.var 3))))

def addLaw : Proof [] (binaryLaw 3) :=
  .impIntro (.impIntro (.impIntro (change (.logical (.premise (.succ (.succ .zero))))
    (add (.logical (.premise (.succ .zero))) (.logical (.premise .zero))))))

def mulLaw : Proof [] (binaryLaw 4) :=
  .impIntro (.impIntro (.impIntro (change (.logical (.premise (.succ (.succ .zero))))
    (mul (.logical (.premise (.succ .zero))) (.logical (.premise .zero))))))

def root (j : Nat) (hi : j = 6 ∨ j = 7) (a b f : Term n) :
    Proof Δ (.eq (.binary (Partial.Walk.run true) (joinCode j a b) f)
      (joinCode j (close a f) (close b f))) := by
  let z := joinCode j a b
  have init := Partial.Walk.beginAt (Δ := Δ) z f
  exact (Partial.Walk.start true z f).eqTrans
    ((Partial.Walk.terms true j hi a b z (TreeScan.Rename.key z f)).eqTrans
      (mapTwo .nodeCode (.refl _) (mapTwo .pairCode (init.apply true a) (init.apply true b))))

def compareAt (j : Nat) (hi : j = 6 ∨ j = 7) (e : Proof Δ (.eq x (joinCode j a b)))
    (l : Proof Δ (known a f)) (r : Proof Δ (known b f)) :
    Proof Δ (.eq (.binary (Partial.Walk.run true) x f) (cmp j (atCode a f) (atCode b f))) :=
  (mapTwo (Partial.Walk.run true) e (.refl _)).eqTrans ((root j hi a b f).eqTrans
    (mapTwo .nodeCode (.refl _) (mapTwo .pairCode l r)))

end Closure

end Operand
end TimeTravelZF.Arithmetic.Certificate.ClaimCode