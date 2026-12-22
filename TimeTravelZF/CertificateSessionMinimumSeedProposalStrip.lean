import TimeTravelZF.CertificateSessionMinimumSeedProposalReduction
set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.MinimumFold.Pack.Physical.Setup.Suffix
open Program PRLogic PRA Scan
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open TreeScan
open TreeScan.Travel (Law cat catNil catCons)
open Script.Scan (passLive)
variable {n : Nat} {Δ : List (Formula n)} {x g y : Term n}
set_option maxHeartbeats 210000
set_option maxRecDepth 7200

/-- Stop at the numeric value of the fixed tail. Every new cell in front
of that tail is strictly larger, even for a variable prefix. -/
def step : Program 3 :=
  let x : Program 3 := .proj 0
  let p := pred.apply₁ x
  let v := readTable.apply₃ x (.proj 1) (rightCode.apply₁ p)
  ifZero.apply₃ (sub.apply₂ x (.proj 2)) (.zero 3)
    (nodeCode.apply₂ (leftCode.apply₁ p) v)
def strip (x y : Term n) := Term.binary (paramCourse step) x y

def openAt (x y : Term n) :
    Proof Δ (.eq (strip x y) (.ternary .ifZero (.binary .sub x y) .zero
      (cons (Script.Scan.hd x) (.ternary .readTable x (.binary (paramTable step) x y)
        (Script.Scan.tl x))))) := by
  let ρ := TreeScan.input x (.binary (paramTable step) x y) y
  have i : Proof Δ (.eq (.app (.proj 0) ρ) x) := .equation (.proj 0 ρ)
  have p := unaryComp .pred _ _ i
  exact (courseEquation step x y).eqTrans
    (ternaryComp .ifZero _ _ _ ρ (binaryComp .sub _ _ _ i (.equation (.proj 2 ρ)))
      (.equation (.zero _)) (binaryComp .nodeCode _ _ _ (unaryComp .leftCode _ _ p)
      (ternaryComp .readTable _ _ _ _ i (.equation (.proj 1 ρ)) (unaryComp .rightCode _ _ p))))

def base (y : Term n) : Proof Δ (.eq (strip y y) .zero) := by
  have e := (mapTwo .sub (zeroAdd (Δ := Δ) y).symmEq (.refl y)).eqTrans (cancelAdd _ _)
  exact (openAt y y).eqTrans ((mapThree .ifZero e (.refl _) (.refl _)).eqTrans (zeroBranch _ _))

def cell (x : Term n) (h : Proof Δ (Internal.lower g y)) :
    Proof Δ (.eq (strip (cons x g) y) (cons x (strip g y))) := by
  have live := diffLive (extendBound (bodySmaller x g) (incBound h))
  refine (openAt _ _).eqTrans ((passLive live).eqTrans ?_)
  have p := (mapOne .pred (nodeEq (Δ := Δ) x g)).eqTrans (predSucc _)
  exact mapTwo .nodeCode ((mapOne .leftCode p).eqTrans (pairFields.left _ _))
    ((mapThree .readTable (.refl _) (.refl _) ((mapOne .rightCode p).eqTrans
      (pairFields.right _ _))).eqTrans (readTail step x g y))

def law : Law where
  claim g y _ := .conj (Internal.lower (cat g y) y) (.eq (strip (cat g y) y) g)
  free _ _ _ := .conj (.eq _ _) (.eq _ _)
  subst := by
    intros
    simp only [Formula.subst,Internal.lower,strip,cat,Term.subst_binary]

def rules : law.Rules where
  nil y _ := .conjIntro
    (replaceBound (catNil y).symmEq (.refl y) (fitOfGap (addZero y)))
    ((mapTwo (paramCourse step) (catNil y) (.refl _)).eqTrans (base y))
  cons x g y _ ih := .conjIntro
    (replaceBound (catCons x g y).symmEq (.refl y)
      (extendBound (withinPrev (bodySmaller x _)) ih.conjLeft))
    ((mapTwo (paramCourse step) (catCons x g y) (.refl y)).eqTrans
      ((cell x ih.conjLeft).eqTrans (mapTwo .nodeCode (.refl x) ih.conjRight)))

def recover (x y : Term n) : Proof Δ (.eq (strip (cat x y) y) x) :=
  (law.prove rules x y .zero).conjRight

end TimeTravelZF.Arithmetic.Certificate.MinimumFold.Pack.Physical.Setup.Suffix
