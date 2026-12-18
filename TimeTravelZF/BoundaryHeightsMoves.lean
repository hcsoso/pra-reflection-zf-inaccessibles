import TimeTravelZF.BoundaryHeightsState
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

namespace Heights
open Travel.Inputs.Archive
variable {dst : Row n}


def roofBound (h : Proof Δ (.eq (.binary (Machine.roofPlan k) b i) (.unary .succ t))) :
    Proof Δ (Internal.lower (.numeral k) i) := by
  let ys : Fin 2 → Term n := Fin.cases b (Fin.cases i Fin.elim0)
  refine casesOf (P := Internal.lower (.numeral k) i) (Q := upper (.numeral k) i)
    (Internal.compare (.numeral k) i) assumeEq ?_
  have lt : Proof (upper (.numeral k) i :: Δ) (Internal.lower i (.unary .succ (.numeral k))) :=
    PairRange.strictBound assumeEq
  exact .absurd (.impElim (.succNotZero t) ((PRA.under _ h).symmEq.eqTrans
    (less (numeralEquation ys k) (.equation (.proj 1 ys)) lt (numeralEquation ys 0))))

def planned (N c : Term n) (old : Proof Δ (state k p b))
    (h : Proof Δ (.eq (.binary (Machine.plan k) b a) (.unary .succ (tag i f e)))) :
    Proof Δ (state k (savedPage p b) (afterBirth k N p b c (tag i f e))) := by
  let x := snd (.unary .pred a)
  apply birth N c f e old
  refine casesOf (branches h) ?_ ?_
  · have hit : Proof (Formula.eq (.binary (Machine.roofPlan k) b x) (.unary .succ (tag i f e)) :: Δ)
        (.eq (.binary (Machine.roofPlan k) b x) (.unary .succ (tag i f e))) := assumeEq
    exact replaceBound (.refl _) ((leftField (readRoof hit)).symmEq.eqTrans (pairFields.left _ _)) (roofBound hit)
  · have info := readInsert (k := k) (b := b) (i := x) (t := tag i f e)
      (Δ := Formula.eq (.binary (Machine.basePlan k) b x) (.unary .succ (tag i f e)) :: Δ) assumeEq
    exact replaceBound (.refl _) ((leftField (Proof.conjRight info)).symmEq.eqTrans (pairFields.left _ _))
      (boundAt (PRA.under _ (.conjLeft old)) (.conjLeft info))

def matched (eq : Proof Δ (matchesRow dst src)) (old : Proof Δ (state k src.log src.board)) :
    Proof Δ (state k dst.log dst.board) :=
  rewriteState (.conjLeft eq) (.conjLeft (.conjRight eq)) old

def drawStep (old : Proof Δ (state k src.log src.board))
    (ok : Proof Δ (drawing k cfg src dst d g m r s a i f x)) :
    Proof Δ (state k dst.log dst.board) := by
  have pre := rewriteState (.refl _) (Proof.conjLeft ok).symmEq old
  exact matched (.conjRight (.conjRight ok))
    (planned cfg.budget .zero (replaceControls (pair r s) pre) (.conjLeft (.conjRight ok)))

def roofs (N i : Term n) (le : Proof Δ (Internal.lower (.numeral k) i)) (ok : Proof Δ (state k p b)) (len : Nat) :
    Proof Δ (state k (Series.logAt k N p b i len) (Series.body k N p b i len)) := by
  induction len with
  | zero => exact ok
  | succ j ih =>
    exact birth N (Series.flag j) .one _ ih le

def pairStep (old : Proof Δ (state k src.log src.board))
    (ok : Proof Δ (pairing k cfg src dst d g m r s a)) :
    Proof Δ (state k dst.log dst.board) := by
  have pre := rewriteState (.refl _) (Proof.conjLeft ok).symmEq old
  exact matched (.conjRight (.conjRight ok))
    (roofs cfg.budget a (.conjLeft (.conjRight ok)) (replaceControls (pair r s) pre) 2)

def anyDraw (old : Proof Δ (state k src.log src.board))
    (ok : Proof Δ (eitherDraw k cfg src dst d g m r s a i f x)) :
    Proof Δ (state k dst.log dst.board) :=
  casesOf ok (drawStep (PRA.under _ old) (.logical (.premise .zero)))
    (pairStep (PRA.under _ old) (.logical (.premise .zero)))

def resetStep (old : Proof Δ (state k src.log src.board))
    (ok : Proof Δ (descending k cfg src dst d g m s x)) :
    Proof Δ (state k dst.log dst.board) := by
  have pre := rewriteState (.refl _) (Proof.conjLeft ok).symmEq old
  exact matched (.conjRight (.conjRight ok)) (replaceControls (pair cfg.budget (.unary .succ x)) pre)

def returnStep (old : Proof Δ (state k src.log src.board))
    (ok : Proof Δ (returning k cfg src dst x y s r a d v g w)) :
    Proof Δ (state k dst.log dst.board) := by
  have h1 := Proof.conjRight ok
  have h2 := Proof.conjRight h1
  have h3 := Proof.conjRight h2
  have h4 := Proof.conjRight h3
  have h5 := Proof.conjRight h4
  have h6 := Proof.conjRight h5
  have h7 := Proof.conjRight h6
  have h8 := Proof.conjRight h7
  have h9 := Proof.conjRight h8
  have h10 := Proof.conjRight h9
  have h11 := Proof.conjRight h10
  have positive := positiveOf (extendBound (.conjLeft h10) (incBound (fitOfGap (zeroAdd dst.grade))))
  have guard : Return.Guards Δ k cfg.budget src.log src.board x y s r a d v g w :=
    ⟨.conjLeft ok,.conjLeft h1,.conjLeft h2,.conjLeft h3,.conjLeft h4,.conjLeft h5,
      .conjLeft h6,positive,.conjLeft h7,.conjLeft h8,.conjLeft h9⟩
  exact matched (.conjRight h11) (travel guard old)

def other (old : Proof Δ (state k src.log src.board))
    (ok : Proof Δ (.imp (descending k cfg src dst d g m c j).neg
      (returning k cfg src dst x y s r a A v B w))) :
    Proof Δ (state k dst.log dst.board) :=
  casesOf ok (resetStep (PRA.under _ old) (.logical (.premise .zero)))
    (returnStep (PRA.under _ old) (.logical (.premise .zero)))

def next (old : Proof Δ (state k src.log src.board)) (ok : Proof Δ (History.transition k cfg src dst t)) :
    Proof Δ (state k dst.log dst.board) :=
  casesOf ok (Heights.anyDraw (PRA.under _ old) (.logical (.premise .zero)))
    (other (PRA.under _ old) (.logical (.premise .zero)))



end Heights

end Region
end Command
end Generate
end History
end Reserve
end Merge
end TimeTravelZF.Inaccessible.Deduction.Permanent
