import TimeTravelZF.BoundaryRegionOpening
set_option autoImplicit false
namespace TimeTravelZF.Inaccessible.Deduction.Permanent
open Arithmetic Arithmetic.Program PRLogic PRA Stopping
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal Script.Scan TreeScan
open TreeScan.Travel TreeScan.Travel.Grid
variable {n k : Nat} {Δ : List (Formula n)} {b i j x y d a g c : Term n}

variable {N p u v s t r m : Term n}
open Target (packed savedPage runBatch)
open Source (cell)

namespace Merge
variable {z w q : Term n}

open Sequence.Journey (addr)
variable {l o f h : Term n}

namespace Reserve
variable {A B C D E F L H J : Term n}

namespace History
variable {R S : Term n}

namespace Generate
variable {policy : Program 3}

namespace Command
variable {cfg : Header n} {src : Row n} {e : Term n}

namespace Region
open Travel.Agreement.ProofTree.Depth


def strictTarget (hy : Proof Δ (inBoard k b y))
    (lt : Proof Δ (Internal.lower (level k b y) (.unary .succ z))) :
    Proof Δ (Internal.lower (cap k b y) z) := by
  refine casesOf (P := Internal.lower y (.numeral k)) (Q := upper y (.numeral k))
    (Internal.compare y (.numeral k)) ?_ ?_
  · have le : Proof (Internal.lower y (.numeral k) :: Δ) (Internal.lower y (.numeral k)) := assumeEq
    have hit := actualSlot (PRA.under _ hy) le
    exact replaceBound ((rawLevel hit).eqTrans (rawHeight true hit).symmEq) (.refl _)
      (withinPrev (PRA.under _ lt))
  · have hj : Proof (upper y (.numeral k) :: Δ) (slotBound k y) := PairRange.strictBound assumeEq
    have bound := replaceBound (levelAt b hj) (.refl _) (PRA.under _ lt)
    have eq := (succAdd z (.binary .sub (.unary .succ y) (.unary .succ z))).symmEq.eqTrans bound
    exact replaceBound (fixedHeight true b hj).symmEq (.refl _)
      (withinOf ((predSucc _).symmEq.eqTrans ((mapOne .pred eq).eqTrans (predSucc _))))

def readLe {m : Nat} {xs : Fin m → Term n} {u v : Program m}
    (a : Proof Δ (.eq (.app u xs) x)) (d : Proof Δ (.eq (.app v xs) y))
    (h : Proof Δ (.eq (.app (Machine.leP u v) xs) .one)) : Proof Δ (Internal.lower y x) := by
  refine casesOf (P := Internal.lower y x) (Q := upper y x) (Internal.compare y x) assumeEq ?_
  have lt : Proof (upper y x :: Δ) (Internal.lower x (.unary .succ y)) := PairRange.strictBound assumeEq
  exact .absurd (.impElim (.succNotZero .zero) ((PRA.under _ h).symmEq.eqTrans
    (less (PRA.under _ d) (PRA.under _ a) lt (numeralEquation xs 0))))

def readEqual {m : Nat} {xs : Fin m → Term n} {u v : Program m}
    (a : Proof Δ (.eq (.app u xs) x)) (b : Proof Δ (.eq (.app v xs) y))
    (h : Proof Δ (.eq (.app (equalP u v) xs) .one)) : Proof Δ (.eq x y) := by
  refine .impElim (.peirce (B := .falsum)) (.impIntro (.absurd ?_))
  exact .impElim (Orient.equalNo (PRA.under _ a) (PRA.under _ b) (.logical (.premise .zero)))
    (PRA.under _ h)

def testBound (hy : Proof Δ (inBoard k b j))
    (h : Proof Δ (Grid.passes (Machine.autoTest k) (pair i j) b)) :
    Proof Δ (Internal.lower (cap k b j) (level k b i)) := by
  let ys : Fin 2 → Term n := Fin.cases (pair i j) (Fin.cases b Fin.elim0)
  have arg : Proof Δ (.eq (.app (.proj 0) ys) (pair i j)) := .equation (.proj 0 ys)
  have board₀ : Proof Δ (.eq (.app (.proj 1) ys) b) := .equation (.proj 1 ys)
  have u := binaryComp (Machine.level k) _ _ ys board₀ (Target.left arg)
  have v := binaryComp (Machine.level k) _ _ ys board₀ (Target.right arg)
  let x := level k b i
  let y := level k b j
  refine casesOf (P := Internal.lower x y) (Q := upper x y) (Internal.compare x y) ?_
    (strictTarget (PRA.under _ hy) (PairRange.strictBound assumeEq))
  let P := Internal.lower x y
  have le : Proof (P :: Δ) P := assumeEq
  have cmp := (binaryComp .sub _ _ ys (PRA.under P v) (PRA.under P u)).eqTrans
    ((mapTwo .sub (.refl _) le.symmEq).eqTrans (subBound _ _))
  have zero := takeZero _ (constNat 2 0) (constNat 2 1) ys cmp (numeralEquation ys 0)
  have alt := Color.rightOr (PRA.under P h)
    (.impIntro (.impElim (.succNotZero .zero) ((Proof.symmEq assumeEq).eqTrans (PRA.under _ zero))))
  have info := Color.both (Proof.conjRight (Color.both alt))
  have large := readLe (numeralEquation ys k) (PRA.under P (Target.right arg)) (.conjLeft info)
  have same := readEqual (PRA.under P u) (PRA.under P v) (.conjRight info)
  have hit := actualSlot (PRA.under P hy) large
  have eq := (rawHeight true hit).eqTrans (rawLevel hit).symmEq
  exact replaceBound eq.symmEq same.symmEq (withinSelf _)

def autoValid (k : Nat) (b : Term n) : Proof Δ (valid k b (automatic k b)) := by
  let ys : Fin 1 → Term n := Fin.cases b Fin.elim0
  have e := binaryComp (Δ := Δ) (Diagram.select (Machine.autoTest k)) (Machine.width k)
    (.proj 0) ys (.refl _) (.equation (.proj 0 ys))
  refine change e (build ?_)
  intro P i j hit
  have data := Color.ungrid hit
  have hy := Proof.conjLeft (Proof.conjRight data)
  exact .conjIntro (.conjLeft data) (.conjIntro hy (testBound hy (.conjRight (.conjRight data))))

end Region
end Command
end Generate
end History
end Reserve
end Merge
end TimeTravelZF.Inaccessible.Deduction.Permanent
