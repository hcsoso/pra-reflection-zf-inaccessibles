import TimeTravelZF.AnchorWidth

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}


namespace TreeScan.Travel.Anchor
open Script.Scan Grid Birth
variable {s N g h x y t a b c d i j r u v z k m : Term n}

def pastDown (u : Term n) := snd (fst (snd u))
def combined (s u z : Term n) :=
  cat (cat (pastDown u) (.binary shiftedEdges (below s) (width u)))
    (column (indices (width u)) (plus (width u) z))

def combinedEq (s a d u v j z : Term n) :
    Proof Δ (.eq (.ternary Trip.arrows u (snd s) (fields a d v j z)) (combined s u z)) := by
  let ys := input u (snd s) (fields a d v j z)
  have old : Proof Δ (.eq (.app (.proj 0) ys) u) := .equation (.proj 0 ys)
  have cur : Proof Δ (.eq (.app (.proj 1) ys) (snd s)) := .equation (.proj 1 ys)
  have f : Proof Δ (.eq (.app (.proj 2) ys) (fields a d v j z)) := .equation (.proj 2 ys)
  have m := unaryComp Lists.size _ ys (unaryComp .leftCode _ ys old)
  have r := secondField (secondField (secondField (secondField f)))
  have l := unaryComp .rightCode _ ys (unaryComp .leftCode _ ys (unaryComp .rightCode _ ys old))
  have h := unaryComp .rightCode _ ys (unaryComp .leftCode _ ys (unaryComp .rightCode _ ys cur))
  exact binaryComp Lists.append _ _ ys
    (binaryComp Lists.append _ _ ys l (binaryComp shiftedEdges _ _ ys h m))
    (binaryComp Diagram.intoSlot _ _ ys (unaryComp Lists.indices _ ys m)
      (binaryComp .add _ _ ys m r))

def projectDown (ds len eq down ctl : Program 3) (ys : Fin 3 → Term n)
    (e : Proof Δ (.eq (.app len ys) m)) (p : Proof Δ (.eq (.app down ys) g))
    (l : Proof Δ (Internal.lower m (.unary .succ i)))
    (r : Proof Δ (Internal.lower m (.unary .succ j))) (hit : Proof Δ (mem g (pair i j))) :
    Proof Δ (mem (pastDown (.app (pairCode.apply₂ ds
      (pairCode.apply₂ (Diagram.saturate.apply₃ len eq down) ctl)) ys)) (pair i j)) := by
  have satOk := ternaryComp Diagram.saturate len eq down ys e (.refl _) p
  have inner := binaryComp .pairCode _ ctl ys satOk (.refl _)
  have rest := (mapOne .rightCode (binaryComp .pairCode ds _ ys (.refl _) inner)).eqTrans
    (pairFields.right _ _)
  have graph := (mapOne .leftCode rest).eqTrans (pairFields.left _ _)
  exact changeMem (mapOne .rightCode graph) (downKeep _ l r hit)

def pasteEdge (a d v k : Term n)
    (l : Proof Δ (Internal.lower (plus (width u) (count s)) (.unary .succ i)))
    (r : Proof Δ (Internal.lower (plus (width u) (count s)) (.unary .succ j)))
    (hit : Proof Δ (mem (combined s u z) (pair i j))) :
    Proof Δ (mem (below (result s a d u v k z)) (pair i j)) := by
  let ys := input u (snd s) (fields a d v k z)
  have old : Proof Δ (.eq (.app (.proj 0) ys) u) := .equation (.proj 0 ys)
  have cur : Proof Δ (.eq (.app (.proj 1) ys) (snd s)) := .equation (.proj 1 ys)
  have len := binaryComp .add _ _ ys
    (unaryComp Lists.size _ ys (unaryComp .leftCode _ ys old))
    (unaryComp Lists.size _ ys (unaryComp .leftCode _ ys cur))
  have board : Proof Δ (.eq (snd (result s a d u v k z))
      (.ternary Trip.pasteBoard u (snd s) (fields a d v k z))) := pairFields.right _ _
  exact changeMem (mapOne .rightCode (mapOne .leftCode (mapOne .rightCode board)))
    (projectDown _ _ _ _ _ ys len (combinedEq s a d u v k z) l r hit)

def shiftedEdge (a d u v k z : Term n) (h : Proof Δ (boundedEdge s i j)) :
    Proof Δ (boundedEdge (result s a d u v k z) (plus (width u) i) (plus (width u) j)) := by
  have l := offset (width u) (Proof.conjLeft h)
  have r := offset (width u) (Proof.conjLeft (Proof.conjRight h))
  have hit := shiftMem (width u) (Proof.conjRight (Proof.conjRight h))
  have eq := (countTrip (Δ := Δ) s a d u v k z).symmEq
  exact .conjIntro (replaceBound eq (.refl _) l) (.conjIntro (replaceBound eq (.refl _) r)
    (pasteEdge a d v k l r (catLeft _ (catRight _ hit))))

end TreeScan.Travel.Anchor

end TimeTravelZF.Aux.Replay.Numeric.Internal
