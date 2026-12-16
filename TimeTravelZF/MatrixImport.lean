import TimeTravelZF.MatrixInputs

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}


namespace TreeScan.Compare
open Script.Scan Lowering Single ZF.Bisimulation

variable {q : Program 3} {x y a b g d l r : Term n}

def importMatrix {xs : Fin 2 → Term n} {u v w c : Program 2}
    (path : Includes (Keep.rule 3) q)
    (ea : Proof Δ (.eq (.app u xs) a)) (eb : Proof Δ (.eq (.app v xs) b))
    (xy : Proof Δ (.eq (.app w xs) (.binary .pairCode x y)))
    (ctx : Proof Δ (.eq (.app c xs) g))
    (sub : Proof Δ (Keep.included g 3 (triple x y a b)))
    (h : Proof Δ (certified q x y a b)) :
    Proof Δ (rawAt q (.app (Source.weakenP
      (Source.Matrix.matrixP.apply₂ (pairCode.apply₂ u v) w) c) xs) g) :=
  Keep.weaken path (binaryComp Source.Matrix.matrixP _ _ xs
    (binaryComp .pairCode _ _ xs ea eb) xy) ctx sub h

def replace (path : Includes (Keep.rule 3) q) (p g : Term n)
    (sub : Proof Δ (Keep.included (translated g) 3 (triple (firstParam p) (leftScript p)
      (inst (rightScript p) (firstParam p)) (inst (rightScript p) (leftScript p)))))
    (h : Proof Δ (certified q (firstParam p) (leftScript p)
      (inst (rightScript p) (firstParam p)) (inst (rightScript p) (leftScript p)))) :
    Proof Δ (rawAt q (.binary Source.substitution p g) (translated g)) := by
  let xs : Fin 2 → Term n := Fin.cases p (Fin.cases g Fin.elim0)
  have param : Proof Δ (.eq (.app (.proj 0) xs) p) := .equation (.proj 0 xs)
  have ctx : Proof Δ (.eq (.app (.proj 1) xs) g) := .equation (.proj 1 xs)
  have i := unaryComp .leftCode _ xs param
  have rest := unaryComp .rightCode _ xs param
  have j := unaryComp .leftCode _ xs rest
  have body := unaryComp .rightCode _ xs rest
  exact importMatrix path (binaryComp formulaInstantiate _ _ xs body i)
    (binaryComp formulaInstantiate _ _ xs body j) (binaryComp .pairCode _ _ xs i j)
    (unaryComp (Source.ctx templates) _ xs ctx) sub h

end TreeScan.Compare
end TimeTravelZF.Aux.Replay.Numeric.Internal
