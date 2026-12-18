import TimeTravelZF.BoundaryRowDispatch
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

namespace BankSeed
variable {X W I U V : Term n}

namespace Numerals
variable {M : Term n}

namespace Batch
variable {P Q : Term n}

namespace Opening
variable {index : Program 1}

/-- Exercise the batch at the live cut. The index is computed from
the original source, independently of the budget and the clock. -/
def policyCode (k : Nat) (index : Program 1) (rest : Program 3) : Program 3 :=
  let prior := pairCode.apply₂ (.zero 3) (compile k (SourceBudget.leading rest))
  let value := index.apply₁ (rightCode.apply₁ (rightCode.apply₁ (.proj 2 : Program 3)))
  let batch := pairCode.apply₂ (constNat 3 1) (pairCode.apply₂ (constNat 3 k) value)
  Program.ifZero.apply₃ (.proj 0) prior
    (Program.ifZero.apply₃ (Program.pred.apply₁ (.proj 0)) batch rest)

def first (k : Nat) (index : Program 1) (rest : Program 3) (v g : Term n) :
    Proof Δ (.eq (.ternary (policyCode k index rest) .zero v g)
      (ordinary (.ternary (compile k (SourceBudget.leading rest)) .zero v g))) := by
  let ys := triple .zero v g
  exact takeZero (.proj 0) _ _ ys (.equation (.proj 0 ys))
    (binaryComp .pairCode (.zero 3) _ ys (.equation (.zero ys)) (.refl _))

def second (k : Nat) (index : Program 1) (rest : Program 3) (v p : Term n) :
    let g := SourceBudget.input k p
    Proof Δ (.eq (.ternary (policyCode k index rest) .one v g)
      (request (.numeral k) (.unary index p))) := by
  let ys := triple .one v (SourceBudget.input k p)
  have op : Proof Δ (.eq (.app (.proj 0) ys) .one) := .equation (.proj 0 ys)
  have data := unaryComp .rightCode _ ys
    (unaryComp .rightCode (.proj 2) ys (.equation (Δ := Δ) (.proj 2 ys)))
  have val := unaryComp index _ ys (data.eqTrans (readRoot k (.unary (SourceBudget.fuel k) p) p).data)
  exact takeSucc _ _ _ ys op (takeZero _ _ _ ys
    ((unaryComp .pred _ ys op).eqTrans (predSucc _))
    (binaryComp .pairCode _ _ ys (numeralEquation ys 1)
      (binaryComp .pairCode _ _ ys (numeralEquation ys k) val)))

def later (k : Nat) (index : Program 1) (rest : Program 3) (v g i : Term n) :
    Proof Δ (.eq (.ternary (policyCode k index rest) (amount i) v g)
      (.ternary rest (amount i) v g)) := by
  let ys := triple (amount i) v g
  have op : Proof Δ (.eq (.app (.proj 0) ys) (amount i)) := .equation (.proj 0 ys)
  exact takeSucc _ _ _ ys op (takeSucc _ _ _ ys
    ((unaryComp .pred _ ys op).eqTrans (predSucc _)) (.refl _))

def seedSame (k : Nat) (index : Program 1) (rest : Program 3) (g : Term n) :
    Proof Δ (.eq (reg k (policyCode k index rest) g .zero)
      (regs k (SourceBudget.leading rest) g .zero)) :=
  (startEq _ _ _).eqTrans (zeroEq _ _ _).symmEq

def firstAction (k : Nat) (index : Program 1) (rest : Program 3) (g : Term n) :
    Proof Δ (.eq (action k (policyCode k index rest) g .zero)
      (ordinary (choiceAt k (compile k (SourceBudget.leading rest)) g .zero))) :=
  (first k index rest _ _).eqTrans (mapTwo .pairCode (.refl _)
    (mapThree _ (.refl _) (seedSame _ _ _ _) (.refl _)))

def sameAtCut (k : Nat) (index : Program 1) (rest : Program 3) (g : Term n) :
    Proof Δ (.eq (reg k (policyCode k index rest) g .one)
      (regs k (SourceBudget.leading rest) g .one)) :=
  (succEq k _ g .zero).eqTrans ((normalEq (seedSame k index rest g) (firstAction k index rest g)
    k (fst g)).eqTrans (nextEq k _ g .zero).symmEq)

def checkFirst (k : Nat) (index : Program 1) (rest : Program 3) (p : Term n) :
    Proof Δ (enabled k (policyCode k index rest) (SourceBudget.input k p) .zero) :=
  normalOK (seedSame k index rest _) (firstAction k index rest _) (.conjLeft (SourceBudget.step k rest p))

def boardSame (k : Nat) (index : Program 1) (rest : Program 3) (g : Term n) :
    Proof Δ (.eq (now k (policyCode k index rest) g .one).board
      (here k (SourceBudget.leading rest) g .one).board) :=
  mapOne .rightCode (mapOne .leftCode (mapOne .leftCode (sameAtCut k index rest g)))

def checkSecond (k : Nat) (index : Program 1) (rest : Program 3) (p : Term n) :
    Proof Δ (enabled k (policyCode k index rest) (SourceBudget.input k p) .one) := by
  let g := SourceBudget.input k p
  have board := boardSame (Δ := Δ) k index rest g
  have fuel := mapOne .leftCode (mapOne .rightCode (mapOne .rightCode (mapOne .rightCode board)))
  have hx := replaceBound (mapOne (Machine.width k) board.symmEq) (.refl _)
    (liveFacts k rest p).hx
  exact rowOK (second k index rest _ p) (.conjIntro
    (liveEq fuel.symmEq (liveFuel k rest p)) hx) _ _ rfl

def tests (k : Nat) (index : Program 1) (rest : Program 3) (p : Term n) :
    Proof Δ (Inputs.passes (check k (policyCode k index rest)) two (SourceBudget.input k p)) :=
  (Inputs.yes (give (checkSecond k index rest p))).eqTrans
    ((Inputs.yes (give (checkFirst k index rest p))).eqTrans (Inputs.empty _ _))

def result (k : Nat) (index : Program 1) (rest : Program 3) (p : Term n) :
    let g := SourceBudget.input k p
    let src := here k (SourceBudget.leading rest) g .one
    Proof Δ (.eq (reg k (policyCode k index rest) g two)
      (encode (write k (header g) src (.numeral k) (.unary index p)))) := by
  let g := SourceBudget.input k p
  let pol := policyCode k index rest
  have eq := (succEq (Δ := Δ) k pol g .one).eqTrans (machineEq _ _ _ _).symmEq
  have move := mapThree (machine k) (.refl (fst g)) (sameAtCut (Δ := Δ) k index rest g)
    (second k index rest (reg k pol g .one) p)
  exact eq.eqTrans (move.eqTrans ((machineEq _ _ _ _).eqTrans (rowEq (.refl _) k _ _)))

end Opening
end Batch
end Numerals
end BankSeed
end Launch
end Command
end Generate
end History
end Reserve
end Merge
end TimeTravelZF.Inaccessible.Deduction.Permanent
