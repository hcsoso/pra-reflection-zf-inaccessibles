import TimeTravelZF.BoundarySourceBudget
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

namespace Launch
variable {driver : Program 3}

namespace SourceBudget
open Theory.Compile
open Travel.Funding (depth demand required)
open Travel.Placement (summary)
open Lowering

def leftTree (k : Nat) (p : Term n) :=
  unaryCell 1 (TreeScan.push (asserted k) .zero)
    (TreeScan.push (asserted k) (Theory.Compile.base k)) (.unary (refutation (k+1)) p)

def cutEq (k : Nat) (p : Term n) :
    Proof Δ (.eq (tree (k+1) p)
      (cutCell (asserted k) (Theory.Compile.base k) (leftTree k p) (bookRoot k))) := by
  let xs : Fin 1 → Term n := Fin.cases p Fin.elim0
  have A : Proof Δ (.eq (.app (assP 1 k) xs) (asserted k)) := constPAt _ xs
  have G := baseAt (Δ := Δ) k xs
  have U := binaryComp .nodeCode _ _ xs A (Proof.equation (.zero xs))
  have L : Proof Δ (.eq (.app (refutation (k+1)) xs) (.unary (refutation (k+1)) p)) := .refl _
  exact buildCell 3 (fixedEq 2 A) G (keepAt U (binaryComp .nodeCode _ _ xs A G) L) (rightAt k xs)

def branch (N x t : Term n) :=
  Formula.conj (Internal.lower (depth x) (.unary .succ (depth t))) (Internal.lower N (demand t))

def depthEq (eq : Proof Δ (.eq x y)) : Proof Δ (.eq (depth x) (depth y)) :=
  mapOne .leftCode (mapOne Aux.Replay.Numeric.scan eq)

def demandEq (eq : Proof Δ (.eq x y)) : Proof Δ (.eq (demand x) (demand y)) :=
  mapOne .leftCode (mapOne .rightCode (mapOne Aux.Replay.Numeric.scan eq))

def cutBounds (eq : Proof Δ (.eq x (cutCell f g l r))) (bound : Proof Δ (Internal.lower N (demand x))) :
    Proof Δ (.conj (Internal.lower N (required f)) (.conj (branch N x l) (branch N x r))) := by
  have size := (depthEq eq).eqTrans (Funding.binaryDepth 1 (tagTerm 2 f) g l r)
  have grades := replaceBound (.refl _) ((demandEq eq).eqTrans (Funding.cutDemand _ _ _ _)) bound
  have top := maxBounds (Δ := Δ) (required f) (larger (demand l) (demand r))
  have children := extendBound grades (.conjRight top)
  have hs := maxBounds (Δ := Δ) (depth l) (depth r)
  have ds := maxBounds (Δ := Δ) (demand l) (demand r)
  exact .conjIntro (extendBound grades (.conjLeft top))
    (.conjIntro (.conjIntro (replaceBound size.symmEq (.refl _) (incBound (.conjLeft hs)))
      (extendBound children (.conjLeft ds)))
      (.conjIntro (replaceBound size.symmEq (.refl _) (incBound (.conjRight hs)))
        (extendBound children (.conjRight ds))))

def unaryBounds (eq : Proof Δ (.eq x (Stock.cellTerm .one u g l .zero)))
    (bound : Proof Δ (Internal.lower N (demand x))) : Proof Δ (branch N x l) := by
  have size := (depthEq eq).eqTrans (Funding.oneDepth _ _ _)
  exact .conjIntro (replaceBound size.symmEq (.refl _) (withinSelf _))
    (replaceBound (.refl _) ((demandEq eq).eqTrans (Funding.oneDemand _ _ _)) bound)

def towerBounds (k : Nat) (p : Term n)
    (bound : Proof Δ (Internal.lower N (demand (tree (k+1) p)))) :
    Proof Δ (.conj (Internal.lower N (required (asserted k)))
      (.conj (branch N (tree (k+1) p) (bookRoot k))
        (.conj (branch N (tree (k+1) p) (leftTree k p))
          (branch N (leftTree k p) (.unary (refutation (k+1)) p))))) := by
  have facts := cutBounds (cutEq k p) bound
  have children := Proof.conjRight facts
  exact .conjIntro (.conjLeft facts) (.conjIntro (.conjRight children)
    (.conjIntro (.conjLeft children) (unaryBounds (.refl _) (.conjRight (.conjLeft children)))))

end SourceBudget
end Launch
end Command
end Generate
end History
end Reserve
end Merge
end TimeTravelZF.Inaccessible.Deduction.Permanent
