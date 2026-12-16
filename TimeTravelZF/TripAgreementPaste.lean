import TimeTravelZF.TripAgreementClose

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}

namespace TreeScan.Travel.Agreement
open Script.Scan Grid Birth Anchor
variable {s N g h x y t a b c d i j r u v z k m p l w f q : Term n}

def raw (s a d u v j : Term n) :=
  cat (cat (cat (equals u) (.binary shiftedEdges (graph s) (width u)))
    (.binary Lists.zipEdges (history v) (shift (history a) (width u))))
    (.ternary Trip.lower u (history d) j)

def pasteLinks : Program 3 :=
  let L := fun p : Program 3 => leftCode.apply₁ p
  let R := fun p : Program 3 => rightCode.apply₁ p
  let hist := fun p => R (R (R p))
  let m := Lists.size.apply₁ (L (.proj 0))
  let eq := Lists.append.apply₂ (L (L (R (.proj 0)))) (shiftedEdges.apply₂ (L (L (R (.proj 1)))) m)
  let p : Program 3 := .proj 2
  let h := Lists.zipEdges.apply₂ (hist (L (R (R p)))) (shiftSlots.apply₂ (hist (L p)) m)
  let below := Trip.lower.apply₃ (.proj 0) (hist (L (R p))) (L (R (R (R p))))
  Lists.append.apply₂ (Lists.append.apply₂ eq h) below

def histEq {p : Program 3} {ys : Fin 3 → Term n} (e : Proof Δ (.eq (.app p ys) x)) :
    Proof Δ (.eq (.app (rightCode.apply₁ (rightCode.apply₁ (rightCode.apply₁ p))) ys) (history x)) :=
  unaryComp .rightCode _ ys (unaryComp .rightCode _ ys (unaryComp .rightCode _ ys e))

def rawEq (s a d u v j z : Term n) :
    Proof Δ (.eq (.ternary pasteLinks u (snd s) (fields a d v j z)) (raw s a d u v j)) := by
  let ys := input u (snd s) (fields a d v j z)
  have old : Proof Δ (.eq (.app (.proj 0) ys) u) := .equation (.proj 0 ys)
  have cur : Proof Δ (.eq (.app (.proj 1) ys) (snd s)) := .equation (.proj 1 ys)
  have f : Proof Δ (.eq (.app (.proj 2) ys) (fields a d v j z)) := .equation (.proj 2 ys)
  have m := unaryComp Lists.size _ ys (unaryComp .leftCode _ ys old)
  have l := unaryComp .leftCode _ ys (unaryComp .leftCode _ ys (unaryComp .rightCode _ ys old))
  have r := unaryComp .leftCode _ ys (unaryComp .leftCode _ ys (unaryComp .rightCode _ ys cur))
  have eq := binaryComp Lists.append _ _ ys l (binaryComp shiftedEdges _ _ ys r m)
  have mark := secondField f
  have pivot := secondField mark
  have zipped := binaryComp Lists.zipEdges _ _ ys (histEq (firstField pivot))
    (binaryComp shiftSlots _ _ ys (histEq (firstField f)) m)
  exact binaryComp Lists.append _ _ ys (binaryComp Lists.append _ _ ys eq zipped)
    (ternaryComp Trip.lower _ _ _ ys old (histEq (firstField mark)) (firstField (secondField pivot)))

def project (ds len eq down ctl : Program 3) (ys : Fin 3 → Term n)
    (e : Proof Δ (.eq (.app len ys) m)) (p : Proof Δ (.eq (.app eq ys) g))
    (q : Proof Δ (.eq (.app down ys) h)) :
    Proof Δ (.eq (equals (.app (pairCode.apply₂ ds
      (pairCode.apply₂ (Diagram.saturate.apply₃ len eq down) ctl)) ys)) (fst (sat m g h))) := by
  have satOk := ternaryComp Diagram.saturate len eq down ys e p q
  have inner := binaryComp .pairCode _ ctl ys satOk (.refl _)
  have rest := (mapOne .rightCode (binaryComp .pairCode ds _ ys (.refl _) inner)).eqTrans
    (pairFields.right _ _)
  exact mapOne .leftCode ((mapOne .leftCode rest).eqTrans (pairFields.left _ _))

def pasteEq (s a d u v j z : Term n) :
    Proof Δ (.eq (graph (result s a d u v j z))
      (fst (sat (plus (width u) (count s)) (raw s a d u v j) (combined s u z)))) := by
  let ys := input u (snd s) (fields a d v j z)
  have old : Proof Δ (.eq (.app (.proj 0) ys) u) := .equation (.proj 0 ys)
  have cur : Proof Δ (.eq (.app (.proj 1) ys) (snd s)) := .equation (.proj 1 ys)
  have len := binaryComp .add _ _ ys
    (unaryComp Lists.size _ ys (unaryComp .leftCode _ ys old))
    (unaryComp Lists.size _ ys (unaryComp .leftCode _ ys cur))
  have board : Proof Δ (.eq (snd (result s a d u v j z))
      (.ternary Trip.pasteBoard u (snd s) (fields a d v j z))) := pairFields.right _ _
  exact (mapOne .leftCode (mapOne .leftCode (mapOne .rightCode board))).eqTrans
    (project _ _ pasteLinks Trip.arrows _ ys len (rawEq _ _ _ _ _ _ _) (combinedEq _ _ _ _ _ _ _))

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
