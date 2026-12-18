import TimeTravelZF.BoundaryRegionInsert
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


variable {xs : Fin 2 → Term n} {U V W : Program 2}

def rightOfZero (h : Proof Δ (.eq (.app (ifZero.apply₃ U V W) xs) x))
    (no : Proof Δ (Formula.eq (.app V xs) x).neg) : Proof Δ (.eq (.app W xs) x) := by
  let y := Term.app U xs
  refine casesOf (P := .eq y .zero) (Q := .eq y (.unary .succ (.unary .pred y))) (zeroCases y) ?_ ?_
  · exact .absurd (.impElim (PRA.under _ no)
      ((takeZero U V W xs assumeEq (.refl _)).symmEq.eqTrans (PRA.under _ h)))
  · exact (takeSucc U V W xs (i := .unary .pred y) assumeEq (.refl _)).symmEq.eqTrans (PRA.under _ h)

def notFail (ys : Fin 2 → Term n) (t : Term n) :
    Proof Δ (Formula.eq (.app (constNat 2 0) ys) (.unary .succ t)).neg :=
  .impIntro (.impElim (.succNotZero t) ((Proof.symmEq assumeEq).eqTrans (numeralEquation ys 0)))

def leftOfOne (h : Proof Δ (.eq (.app (ifOne U V W) xs) x))
    (no : Proof Δ (Formula.eq (.app W xs) x).neg) : Proof Δ (.eq (.app V xs) x) := by
  refine Orient.split (.eq (.app U xs) .one) ?_ ?_
  · exact (Orient.selectYes (p := U) (u := V) (v := W) (xs := xs) assumeEq (.refl _)).symmEq.eqTrans
      (PRA.under _ h)
  · exact .absurd (.impElim (PRA.under _ no)
      ((Orient.selectNo (p := U) (u := V) (v := W) (xs := xs) (.logical (.premise .zero))
        (.refl _)).symmEq.eqTrans (PRA.under _ h)))

def branches (h : Proof Δ (.eq (.binary (Machine.plan k) b a) (.unary .succ t))) :
    let x := snd (.unary .pred a)
    Proof Δ (.imp (Formula.eq (.binary (Machine.roofPlan k) b x) (.unary .succ t)).neg
      (.eq (.binary (Machine.basePlan k) b x) (.unary .succ t))) := by
  let ys : Fin 2 → Term n := Fin.cases b (Fin.cases a Fin.elim0)
  have step := rightOfZero h (notFail ys t)
  have state : Proof Δ (.eq (.app (.proj 0) ys) b) := .equation (.proj 0 ys)
  have data := unaryComp .rightCode _ ys (unaryComp .pred (.proj 1) ys (.equation (Δ := Δ) (.proj 1 ys)))
  have r := binaryComp (Machine.roofPlan k) _ _ ys state data
  have l := binaryComp (Machine.basePlan k) _ _ ys state data
  refine .impIntro ((PRA.under _ l).symmEq.eqTrans (leftOfOne (rightOfZero (PRA.under _ step) ?_)
    (notFail ys t)))
  exact .impIntro (.impElim (.logical (.premise (.succ .zero)))
    ((PRA.under _ (PRA.under _ r)).symmEq.eqTrans assumeEq))

def readRoof (h : Proof Δ (.eq (.binary (Machine.roofPlan k) b i) (.unary .succ t))) :
    Proof Δ (.eq t (roofLabel k b i)) := by
  let ys : Fin 2 → Term n := Fin.cases b (Fin.cases i Fin.elim0)
  refine casesOf (P := Internal.lower (.numeral k) i) (Q := upper (.numeral k) i)
    (Internal.compare (.numeral k) i) ?_ ?_
  · have eq := (PRA.under _ h).symmEq.eqTrans (roofProposal b assumeEq)
    exact (predSucc _).symmEq.eqTrans ((mapOne .pred eq).eqTrans (predSucc _))
  · have lt : Proof (upper (.numeral k) i :: Δ) (Internal.lower i (.unary .succ (.numeral k))) :=
      PairRange.strictBound assumeEq
    exact .absurd (.impElim (.succNotZero t) ((PRA.under _ h).symmEq.eqTrans
      (less (numeralEquation ys k) (.equation (.proj 1 ys)) lt (numeralEquation ys 0))))

def readInsert (h : Proof Δ (.eq (.binary (Machine.basePlan k) b i) (.unary .succ t))) :
    Proof Δ (.conj (inBoard k b i) (.eq t (insertLabel k b i))) := by
  let ys : Fin 2 → Term n := Fin.cases b (Fin.cases i Fin.elim0)
  refine casesOf (P := Internal.lower i (width k b)) (Q := upper i (width k b))
    (Internal.compare i (width k b)) ?_ ?_
  · have le : Proof (Internal.lower i (width k b) :: Δ) (Internal.lower i (width k b)) := assumeEq
    have w := unaryComp (Machine.width k) (.proj 0) ys (Proof.equation (Δ := Internal.lower i (width k b) :: Δ) (.proj 0 ys))
    have cmp := (binaryComp .sub _ (.proj 1) ys w (.equation (.proj 1 ys))).eqTrans
      ((mapTwo .sub (.refl _) le.symmEq).eqTrans (subBound _ _))
    exact .absurd (.impElim (.succNotZero t) ((PRA.under _ h).symmEq.eqTrans
      (takeZero _ _ _ ys cmp (numeralEquation ys 0))))
  · have hi : Proof (upper i (width k b) :: Δ) (inBoard k b i) := PairRange.strictBound assumeEq
    have eq := (PRA.under _ h).symmEq.eqTrans (insertProposal hi)
    exact .conjIntro hi ((predSucc _).symmEq.eqTrans ((mapOne .pred eq).eqTrans (predSucc _)))

end Region
end Command
end Generate
end History
end Reserve
end Merge
end TimeTravelZF.Inaccessible.Deduction.Permanent
