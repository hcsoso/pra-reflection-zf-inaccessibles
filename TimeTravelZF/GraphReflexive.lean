import TimeTravelZF.GraphClosure

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}


namespace TreeScan.Travel.Grid
open Script.Scan
variable {x y i j k g h a b c d t u v : Term n}

def glue : Program 2 :=
  let i := leftCode.apply₁ (Program.proj (n := 2) 0)
  let j := rightCode.apply₁ (Program.proj (n := 2) 0)
  orP (orP (equalP i j) (rel (.proj 1) i j)) (rel (.proj 1) j i)

def diagonal (i g : Term n) : Proof Δ (passes glue (pair i i) g) := by
  let ys : Fin 2 → Term n := Fin.cases (pair i i) (Fin.cases g Fin.elim0)
  have p : Proof Δ (.eq (.app (.proj 0) ys) (pair i i)) := .equation (.proj 0 ys)
  have l := (unaryComp .leftCode _ ys p).eqTrans (pairFields.left _ _)
  have r := (unaryComp .rightCode _ ys p).eqTrans (pairFields.right _ _)
  exact Orient.selectYes (Orient.selectYes (Orient.equalYes l r) (oneEq ys)) (oneEq ys)

def eqPart (d g : Term n) := Term.binary Diagram.closeEdges d (address glue d g)
def sat (d g a : Term n) := Term.ternary Diagram.saturate d g a

def satEq (d g a : Term n) : Proof Δ (.eq (fst (sat d g a)) (eqPart d g)) := by
  let ys := input d g a
  have x : Proof Δ (.eq (.app (.proj 0) ys) d) := .equation (.proj 0 ys)
  have y : Proof Δ (.eq (.app (.proj 1) ys) g) := .equation (.proj 1 ys)
  exact firstPair _ _ ys (binaryComp Diagram.closeEdges _ _ ys x
    (binaryComp (Diagram.select glue) _ _ ys x y))

def reflexive (g a : Term n) (bound : Proof Δ (Internal.lower d (.unary .succ i))) :
    Proof Δ (mem (fst (sat d g a)) (pair i i)) :=
  changeMem ((satEq d g a).eqTrans (closeEq _ _))
    (through bound bound (edge bound bound (diagonal i g)) d)

def equals (board : Term n) := fst (fst (snd board))

def boardRefl (ds count eq down ctl : Program 3) (ys : Fin 3 → Term n)
    (e : Proof Δ (.eq (.app count ys) d)) (bound : Proof Δ (Internal.lower d (.unary .succ i))) :
    Proof Δ (mem (equals (.app (pairCode.apply₂ ds
      (pairCode.apply₂ (Diagram.saturate.apply₃ count eq down) ctl)) ys)) (pair i i)) := by
  have satOk := ternaryComp Diagram.saturate count eq down ys e (.refl _) (.refl _)
  have inner := binaryComp .pairCode _ ctl ys satOk (.refl _)
  have rest := (mapOne .rightCode (binaryComp .pairCode ds _ ys (.refl _) inner)).eqTrans
    (pairFields.right _ _)
  have graph := (mapOne .leftCode rest).eqTrans (pairFields.left _ _)
  exact changeMem (mapOne .leftCode graph) (reflexive _ _ bound)

variable {s z : Term n}

def resultRefl (a d v j z : Term n)
    (bound : Proof Δ (Internal.lower (plus (width u) (size (dots s))) (.unary .succ i))) :
    Proof Δ (same (result s a d u v j z) i i) := by
  let ys := input u (snd s) (fields a d v j z)
  have old : Proof Δ (.eq (.app (.proj 0) ys) u) := .equation (.proj 0 ys)
  have cur : Proof Δ (.eq (.app (.proj 1) ys) (snd s)) := .equation (.proj 1 ys)
  have count := binaryComp .add _ _ ys
    (unaryComp Lists.size _ ys (unaryComp .leftCode _ ys old))
    (unaryComp Lists.size _ ys (unaryComp .leftCode _ ys cur))
  have board : Proof Δ (.eq (snd (result s a d u v j z))
      (.ternary Trip.pasteBoard u (snd s) (fields a d v j z))) := pairFields.right _ _
  exact changeMem (mapOne .leftCode (mapOne .leftCode (mapOne .rightCode board)))
    (boardRefl _ _ _ _ _ ys count bound)

end TreeScan.Travel.Grid

end TimeTravelZF.Aux.Replay.Numeric.Internal
