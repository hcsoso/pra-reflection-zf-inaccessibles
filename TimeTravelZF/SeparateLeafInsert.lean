import TimeTravelZF.SeparateLeafKeys

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}


namespace TreeScan.Separate
open Script.Scan ZF.Bisimulation Lowering Witness
open Source.Family (arg lawP atom comparisonP)
open Source.Schema (selectP selectMatrix liftRaw extract single)
open Source.Skeleton (selectRaw)
open Source.Clause (extend renderP)
local notation "C" => Source.Matrix.cons

variable {a b x y d k : Term n} {xs : Fin 2 → Term n}
variable {p u v g h f l : Program 2} {q : Program 3}

namespace Leaf
open Source.Quote (form op)
open Source.Skeleton (formP instr)

def commonRoof (path : Paths q) (i j : Nat) (mem : Proof Δ (Has xs g (form (common i j).neg))) :
    Proof Δ (Checked q xs (cellP 0 (op (.commonRoof i j)) g (constNat 2 0) (constNat 2 0)) g) := by
  let ys : Fin 1 → Term n := Fin.cases (pair i j) Fin.elim0
  have l : Proof Δ (.eq (.app .leftCode ys) (.numeral i)) := pairFields.left _ _
  have r : Proof Δ (.eq (.app .rightCode ys) (.numeral j)) := pairFields.right _ _
  have z := numeralEquation (Δ := Δ) ys 0
  have key := fixedEq 10 (joined (fixedEq 3 z) (joined
    (tag 2 (unaryComp .succ _ ys l) z) (tag 2 (unaryComp .succ _ ys r) z)))
  have rhs := fixedEq 10 (joined (fixedEq 3 (numeralEquation (Δ := Δ) xs 0))
    (joined (precEq xs (i+1) 0) (precEq xs (j+1) 0)))
  exact quoted path.common (fixedEq 17 (binaryComp .pairCode _ _ xs (numeralEquation xs i)
    (numeralEquation xs j))) (.conjIntro (negativeKey key rhs mem) (.refl _))

def insert (path : Paths q) (sc : Proof Δ (fitsAt d a))
    (e : Proof Δ (.eq (.app (.proj 0) xs) a))
    (roof : Proof Δ (Has xs g (form (.roof 0))))
    (lt : Proof Δ (Has xs g (form (.prec 1 0))))
    (bad : Proof Δ (Has xs g (formP seed 1 (insertAt 1 0 testCode).neg))) :
    Proof Δ (Checked q xs (cellP 0 (Source.Skeleton.instr seed 1 (.insertFailures 1 0 testCode)) g
      (constNat 2 0) (constNat 2 0)) g) := by
  let ys : Fin 1 → Term n := Fin.cases (payload a) Fin.elim0
  have i : Proof Δ (.eq (.app .leftCode ys) .one) := pairFields.left _ _
  have t : Proof Δ (.eq (.app .rightCode ys) (.binary .pairCode .zero (predicate a))) :=
    pairFields.right _ _
  have b := (unaryComp .leftCode _ ys t).eqTrans (pairFields.left _ _)
  have z := numeralEquation (Δ := Δ) xs 0
  have opEq := fixedEq 18 (binaryComp .pairCode _ _ xs (numeralEquation xs 1)
    (binaryComp .pairCode _ _ xs z (rawMatrix sc e)))
  have value : Proof Δ (.eq (.unary TriggerKeys.insertKey (payload a))
      (.unary TriggerKeys.insertKey (payload a))) := .refl _
  exact quoted path.insert opEq (.conjIntro (atKey (fixedEq 3 b) (fixedEq 3 z) roof)
    (.conjIntro (atKey (tag 2 i b) (precEq xs 1 0) lt)
      (.conjIntro (negativeKey value (inserted sc e) bad) (.refl _))))

end Leaf

end TreeScan.Separate

end TimeTravelZF.Aux.Replay.Numeric.Internal
