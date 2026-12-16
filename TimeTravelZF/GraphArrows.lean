import TimeTravelZF.GraphExists

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}


namespace TreeScan.Travel.Grid
open Script.Scan
variable {x y i j k g h a b c d t u v : Term n}

def witness : Program 2 :=
  let ij := leftCode.apply₁ (Program.proj (n := 2) 1)
  let eq := rightCode.apply₁ (Program.proj (n := 2) 1)
  andP (rel eq (leftCode.apply₁ ij) (leftCode.apply₁ (.proj 0)))
    (rel eq (rightCode.apply₁ (.proj 0)) (rightCode.apply₁ ij))

def arrows : Program 2 :=
  (Lists.existsIn witness).apply₂ (rightCode.apply₁ (.proj 1))
    (pairCode.apply₂ (.proj 0) (leftCode.apply₁ (.proj 1)))

def matchesEdge (l : Proof Δ (mem g (pair i x))) (r : Proof Δ (mem g (pair y j))) :
    Proof Δ (passes witness (pair x y) (pair (pair i j) g)) := by
  let ys : Fin 2 → Term n := Fin.cases (pair x y) (Fin.cases (pair (pair i j) g) Fin.elim0)
  have p : Proof Δ (.eq (.app (.proj 0) ys) (pair x y)) := .equation (.proj 0 ys)
  have q : Proof Δ (.eq (.app (.proj 1) ys) (pair (pair i j) g)) := .equation (.proj 1 ys)
  have ij := (unaryComp .leftCode _ ys q).eqTrans (pairFields.left _ _)
  have eq := (unaryComp .rightCode _ ys q).eqTrans (pairFields.right _ _)
  have a := (unaryComp .leftCode _ ys ij).eqTrans (pairFields.left _ _)
  have b := (unaryComp .rightCode _ ys ij).eqTrans (pairFields.right _ _)
  have c := (unaryComp .leftCode _ ys p).eqTrans (pairFields.left _ _)
  have e := (unaryComp .rightCode _ ys p).eqTrans (pairFields.right _ _)
  exact Orient.selectYes ((binaryComp Lists.member _ _ ys eq
    (binaryComp .pairCode _ _ ys a c)).eqTrans l)
    ((binaryComp Lists.member _ _ ys eq (binaryComp .pairCode _ _ ys e b)).eqTrans r)

def arrowPass (l : Proof Δ (mem g (pair i x))) (r : Proof Δ (mem g (pair y j)))
    (hit : Proof Δ (mem a (pair x y))) : Proof Δ (passes arrows (pair i j) (pair g a)) := by
  let ys : Fin 2 → Term n := Fin.cases (pair i j) (Fin.cases (pair g a) Fin.elim0)
  have p : Proof Δ (.eq (.app (.proj 0) ys) (pair i j)) := .equation (.proj 0 ys)
  have q : Proof Δ (.eq (.app (.proj 1) ys) (pair g a)) := .equation (.proj 1 ys)
  have eq := (unaryComp .leftCode _ ys q).eqTrans (pairFields.left _ _)
  have ds := (unaryComp .rightCode _ ys q).eqTrans (pairFields.right _ _)
  exact (binaryComp (Lists.existsIn witness) _ _ ys ds (binaryComp .pairCode _ _ ys p eq)).eqTrans
    (anyOf (matchesEdge l r) hit)

def downEq (d g a : Term n) : Proof Δ (.eq (snd (sat d g a))
    (.binary Diagram.closeEdges d (address arrows d (pair (eqPart d g) a)))) := by
  let ys := input d g a
  have m : Proof Δ (.eq (.app (.proj 0) ys) d) := .equation (.proj 0 ys)
  have e : Proof Δ (.eq (.app (.proj 1) ys) g) := .equation (.proj 1 ys)
  have t : Proof Δ (.eq (.app (.proj 2) ys) a) := .equation (.proj 2 ys)
  have eq := binaryComp Diagram.closeEdges _ _ ys m (binaryComp (Diagram.select glue) _ _ ys m e)
  have ar := binaryComp (Diagram.select arrows) _ _ ys m (binaryComp .pairCode _ _ ys eq t)
  exact (mapOne .rightCode (binaryComp .pairCode _ _ ys eq
    (binaryComp Diagram.closeEdges _ _ ys m ar))).eqTrans (pairFields.right _ _)

def downKeep (g : Term n) (l : Proof Δ (Internal.lower d (.unary .succ i)))
    (r : Proof Δ (Internal.lower d (.unary .succ j))) (hit : Proof Δ (mem a (pair i j))) :
    Proof Δ (mem (snd (sat d g a)) (pair i j)) := by
  have ll := changeMem (satEq d g a).symmEq (reflexive g a l)
  have rr := changeMem (satEq d g a).symmEq (reflexive g a r)
  exact changeMem ((downEq d g a).eqTrans (closeEq _ _))
    (through l r (edge l r (arrowPass ll rr hit)) d)

end TreeScan.Travel.Grid

end TimeTravelZF.Aux.Replay.Numeric.Internal
