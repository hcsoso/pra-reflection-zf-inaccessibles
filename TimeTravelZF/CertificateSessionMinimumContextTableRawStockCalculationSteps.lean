import TimeTravelZF.CertificateSessionMinimumContextTableRawStockCalculation
set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Parameter.ScanTable.LaunchCode.Joint.Stock.RawLeaf
open Program PRLogic PRA Scan
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open Script.Scan TreeScan Lowering TreeScan.Library
open TreeScan.Travel TreeScan.Travel.Inputs
open TreeScan.Travel.Agreement.ProofTree.Depth
variable {n : Nat} {Δ : List (Formula n)} {x y z w a b d g : Term n}
set_option maxHeartbeats 700000
set_option maxRecDepth 6000
set_option pp.maxSteps 130
attribute [local irreducible] Arithmetic.Certificate.program
attribute [local irreducible] TreeScan.scan


namespace Calculation
open Number (val)
variable {p q l r u v c t : Term n}

def fact (w a b : Term n) := Formula.eq (val w a) (val w b)
def solved (w x : Term n) := fact w (TreeScan.shape x) (instr x)

def change (h : Proof Δ (same a b c d)) (k : Proof Δ (fact w c d)) :
    Proof Δ (fact w a b) :=
  (mapTwo numberValue h.conjLeft (.refl _)).eqTrans
    (k.eqTrans (mapTwo numberValue h.conjRight.symmEq (.refl _)))

def sumZero (w b : Term n) : Proof Δ (fact w (joinCode 3 b nil) b) :=
  (Eval.addEq b nil _).eqTrans ((mapTwo .add (.refl _) (Eval.zeroEq _ _)).eqTrans (addZero _))
def sumNext (w a b : Term n) :
    Proof Δ (fact w (joinCode 3 a (inc b)) (inc (joinCode 3 a b))) :=
  (Eval.addEq a (inc b) _).eqTrans ((mapTwo .add (.refl _) (Eval.succEq b _)).eqTrans
    ((addSucc _ _).eqTrans ((mapOne .succ (Eval.addEq _ _ _).symmEq).eqTrans
      (Eval.succEq _ _).symmEq)))
def productZero (w a : Term n) : Proof Δ (fact w (joinCode 4 a nil) nil) :=
  (Eval.mulEq a nil _).eqTrans ((mapTwo .mul (.refl _) (Eval.zeroEq _ _)).eqTrans
    ((mulZero _).eqTrans (Eval.zeroEq _ _).symmEq))
def productNext (w a b : Term n) :
    Proof Δ (fact w (joinCode 4 a (inc b)) (joinCode 3 (joinCode 4 a b) a)) :=
  (Eval.mulEq a (inc b) _).eqTrans ((mapTwo .mul (.refl _) (Eval.succEq b _)).eqTrans
    ((mulSucc _ _).eqTrans ((mapTwo .add (Eval.mulEq _ _ _).symmEq (.refl _)).eqTrans
      (Eval.addEq _ _ _).symmEq)))

def solve (j : Rule) (truth : Proof Δ (Truth.checked w (ctx x) u v))
    (hl : Proof Δ (.imp (left x l) (solved w (lhs x))))
    (hr : Proof Δ (.imp (right x r) (solved w (rhs x))))
    (h : Proof Δ (localTest j x l r)) : Proof Δ (solved w x) := by
  cases j with
  | hyp => exact Number.read truth h
  | refl => exact mapTwo numberValue h (.refl _)
  | symm => exact change h.conjRight (hl.impElim h.conjLeft).symmEq
  | trans =>
    have e := mapTwo numberValue h.conjRight.conjRight.conjRight (.refl (Env.nums w))
    exact change h.conjRight.conjRight.conjLeft ((hl.impElim h.conjLeft).eqTrans
      (e.eqTrans (hr.impElim h.conjRight.conjLeft)))
  | succ =>
    exact change h.conjRight ((Eval.succEq _ _).eqTrans
      ((mapOne .succ (hl.impElim h.conjLeft)).eqTrans (Eval.succEq _ _).symmEq))
  | inject =>
    have e : Proof Δ (fact w (inc (TreeScan.shape x)) (inc (instr x))) := change (.conjIntro h.conjRight.conjLeft.symmEq h.conjRight.conjRight.symmEq) (hl.impElim h.conjLeft)
    have a := (Eval.succEq _ _).symmEq.eqTrans (e.eqTrans (Eval.succEq _ _))
    exact (predSucc _).symmEq.eqTrans ((mapOne .pred a).eqTrans (predSucc _))
  | add =>
    exact change h.conjRight.conjRight ((Eval.addEq _ _ _).eqTrans
      ((mapTwo .add (hl.impElim h.conjLeft) (hr.impElim h.conjRight.conjLeft)).eqTrans
        (Eval.addEq _ _ _).symmEq))
  | mul =>
    exact change h.conjRight.conjRight ((Eval.mulEq _ _ _).eqTrans
      ((mapTwo .mul (hl.impElim h.conjLeft) (hr.impElim h.conjRight.conjLeft)).eqTrans
        (Eval.mulEq _ _ _).symmEq))
  | addZero => exact change h (sumZero _ _)
  | addSucc => exact change h (sumNext _ _ _)
  | mulZero => exact change h (productZero _ _)
  | mulSucc => exact change h (productNext _ _ _)

end Calculation
end TimeTravelZF.Arithmetic.Certificate.Parameter.ScanTable.LaunchCode.Joint.Stock.RawLeaf
