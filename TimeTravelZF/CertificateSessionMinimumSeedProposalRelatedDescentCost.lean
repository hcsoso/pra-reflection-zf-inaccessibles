import TimeTravelZF.CertificateSessionMinimumSeedProposalRelatedDescentExecute
import TimeTravelZF.CertificateSessionMinimumSeedProposalOuterOpenNumber
import TimeTravelZF.CertificateSessionMinimumSeedProposalStockAccess
import TimeTravelZF.CertificateSessionMinimumSeedScannerEither
import TimeTravelZF.CertificateSessionMinimumSeedSwitchLoop
import TimeTravelZF.CertificateSessionMinimumSeedScannerGenerator
set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Parameter.ScanTable.LaunchCode.ForEngine.Outer
open Program PRLogic PRA Scan Assembly
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open TreeScan
open TreeScan.Travel.Agreement hiding project
open Uniform.Fields.SeedScanner
open ClaimCode.Path.ArithmeticRead (direct directValid)
open ClaimCode.Path (fromEnv)
open Template (Row HistoryRow)
open Template.Standard (Admissible)
open Pattern (Slots)
open MinimumFold.Pack (Expressible)
open MinimumFold.Pack.ContextCode
open Uniform (hypotheses)
variable {n m d : Nat} {Δ : List (Formula n)} {Γ : List (Formula 2)}
variable {w g a b c x y z : Term 2} {L : HistoryInduction.Language}
set_option maxHeartbeats 450000
set_option maxRecDepth 7500
set_option pp.maxSteps 130
open TreeScan.Travel (size cat catNil)
open CompileTerm.Checked.Cursor (post state subState preNil atTail atHead splitPost atEnd)
variable {i t : Term n}
open TreeScan.Travel.Inputs.Test (termEq)
open Inaccessible.Deduction.Permanent.Merge.Reserve.History (numberSubst)
variable {e p q r u v : Term n}
open TreeScan.Travel (fst snd pair)
open MinimumFold.Pack (bind)
open PathFold.Packed
open Loop (X I)
open TreeScan.Travel.Inputs
open TreeScan.Travel (Law catCons)
open Scan.MP
open Stopping
open Uniform.Fields.SeedScanner.Quote (Link)
open SourceProgram.Checked.AllowanceRead (target)
open Safe (apply3)


namespace Descent
open TupleCode (first rest)
open Script.Scan (nonzeroTerm liveEq)
open Traversal (Rules choose)
attribute [local irreducible] Arithmetic.Certificate.program
variable {x y z a b d k s l h j w : Term n}


namespace Driver
variable {D : Driver}
open Sequence (headEq restEq)

def price (x : Term n) := Term.unary Traversal.count x
def amount (x y : Term n) := Term.unary .succ (.binary .add x (.unary .succ (.unary .succ y)))

def priceZero : Proof Δ (.eq (price (n := n) .zero) .one) :=
  (Proof.equation (.recZero (constNat 0 1) Traversal.update Fin.elim0)).eqTrans (constantAt 1 _)

def priceNext (x : Term n) :
    Proof Δ (.eq (price (.unary .succ x)) (amount (price x) (price x))) := by
  let σ := slots x (price x)
  have e : Proof Δ (.eq (.app (.proj 1) σ) (price x)) := .equation (.proj 1 σ)
  refine (Proof.equation (.recSucc (constNat 0 1) Traversal.update Fin.elim0 x)).eqTrans ?_
  refine (binaryComp .add _ _ σ (binaryComp .add _ _ σ e e) (constantAt 3 _)).eqTrans ?_
  exact (addSucc _ _).eqTrans (mapOne .succ ((addAssoc _ _ _).eqTrans
    (mapTwo .add (.refl _) ((addSucc _ _).eqTrans
      (mapOne .succ ((addSucc _ _).eqTrans (mapOne .succ (addZero _))))))))

def bump (h : Proof Δ (Internal.lower x y)) :
    Proof Δ (Internal.lower (.unary .succ x) (.unary .succ y)) :=
  withinOf ((succAdd _ _).eqTrans (mapOne .succ h))

def addBoth (h : Proof Δ (Internal.lower x y)) (g : Proof Δ (Internal.lower a b)) :
    Proof Δ (Internal.lower (.binary .add x a) (.binary .add y b)) :=
  extendBound (extendCost h a)
    (replaceBound (addComm _ _) (addComm _ _) (extendCost g y))

def amountBound (h : Proof Δ (Internal.lower x y)) (g : Proof Δ (Internal.lower a b)) :
    Proof Δ (Internal.lower (amount x a) (amount y b)) :=
  bump (addBoth h (bump (bump g)))

def priceMore (x : Term n) : Proof Δ (Internal.lower (price (.unary .succ x)) (price x)) :=
  replaceBound (priceNext x).symmEq (.refl _)
    (withinOf (addSucc (price x) (.unary .succ (.unary .succ (price x)))))

def growth (x d : Term n) := Internal.lower (price (.binary .add x d)) (price x)
theorem growthSub (x d : Term n) (σ : Fin n → Term m) :
    (growth x d).subst σ = growth (x.subst σ) (d.subst σ) := by
  simp only [growth,Internal.lower,price,Formula.subst,Term.subst_binary,Term.subst_unary]
def growthAll (x i : Term n) : Proof Δ (growth x i) := by
  let A := growth (rise x) (.var 0)
  have h : Proof Δ (.all A) := by
    refine .induction A (.eq _ _) ?_ ?_
    · simp only [A,Formula.instantiate,growthSub,dropRise,Term.subst,Fin.cases_zero]
      exact replaceBound (mapOne Traversal.count (addZero x).symmEq) (.refl _) (withinSelf _)
    · simp only [A,atSuccessor,growthSub,stepRise,Term.subst,Fin.cases_zero]
      exact .impIntro (extendBound
        (replaceBound (mapOne Traversal.count (addSucc _ _).symmEq) (.refl _) (priceMore _))
        (.logical (.premise .zero)))
  simpa only [A,Formula.instantiate,growthSub,dropRise,Term.subst,Fin.cases_zero] using Proof.allElim i h

def priceMono (h : Proof Δ (Internal.lower x y)) : Proof Δ (Internal.lower (price x) (price y)) :=
  replaceBound (mapOne Traversal.count h) (.refl _) (growthAll _ _)

def positive (D : Driver) (s : Term n) : Proof Δ (Internal.lower (D.pay s) .one) :=
  replaceBound (.refl _) priceZero (priceMono (withinOf (zeroAdd _)))

def costPair (l : Proof Δ (Internal.lower x (.unary .succ a)))
    (r : Proof Δ (Internal.lower x (.unary .succ b))) :
    Proof Δ (Internal.lower (price x) (amount (price a) (price b))) := by
  have e := (succAdd _ _).symmEq.eqTrans l
  have q := (mapOne .succ ((mapOne .pred e.symmEq).eqTrans (predSucc _))).eqTrans e
  exact replaceBound ((priceNext _).symmEq.eqTrans (mapOne Traversal.count q)) (.refl _)
    (amountBound (priceMono (spend l)) (priceMono (spend r)))

def costUnary (D : Driver) (l : Proof Δ (Internal.lower (.unary D.rank s) (.unary .succ (.unary D.rank (D.left s)))))
    (e : Proof Δ (.eq (.unary .pred (D.degree s)) .zero)) :
    Proof Δ (Internal.lower (D.pay s) (.unary .succ (.binary .add (D.pay (D.left s)) (D.fee s .zero)))) := by
  have f : Proof Δ (.eq (D.fee s .zero) .one) := (zeroBranch _ _).eqTrans (chooseZero e _ _)
  refine extendBound (costPair l l) (bump (addBoth (withinSelf _) ?_))
  exact replaceBound (.refl _) f.symmEq (bump (withinOf (zeroAdd _)))

def costBinary (D : Driver)
    (l : Proof Δ (Internal.lower (.unary D.rank s) (.unary .succ (.unary D.rank (D.left s)))))
    (r : Proof Δ (Internal.lower (.unary D.rank s) (.unary .succ (.unary D.rank (D.right s)))))
    (e : Proof Δ (nonzeroTerm (.unary .pred (D.degree s)))) :
    Proof Δ (Internal.lower (D.pay s) (.unary .succ (.binary .add (D.pay (D.left s)) (D.fee s .zero)))) :=
  replaceBound (.refl _) (mapOne .succ (mapTwo .add (.refl _)
    ((zeroBranch _ _).eqTrans (chooseLive e _ _)).symmEq)) (costPair l r)
end Driver
end Descent
end TimeTravelZF.Arithmetic.Certificate.Parameter.ScanTable.LaunchCode.ForEngine.Outer