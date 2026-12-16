import TimeTravelZF.TripTransform

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}


namespace TreeScan.Travel
open Script.Scan Arithmetic.Program.Batch
variable {s N x z y t j a b c d u v w : Term n}
variable {xs : Fin 3 → Term n} {p q r : Program 3}

def width (u : Term n) := size (fst u)
def cap (a : Term n) := Term.unary .pred (credit a)
def carriedList (s u a : Term n) :=
  mapped carryDot (dots s) (pair (width u) (cap a))
def pasted (s u a : Term n) := cat (fst u) (carriedList s u a)

def dotsEq (u s a : Term n) :
    Proof Δ (.eq (.ternary pasteDots u (snd s) (credit a)) (pasted s u a)) := by
  let ys := input u (snd s) (credit a)
  have old : Proof Δ (.eq (.app (.proj 0) ys) u) := .equation (.proj 0 ys)
  have cur : Proof Δ (.eq (.app (.proj 1) ys) (snd s)) := .equation (.proj 1 ys)
  have amount : Proof Δ (.eq (.app (.proj 2) ys) (credit a)) := .equation (.proj 2 ys)
  have past := unaryComp .leftCode _ ys old
  have now := unaryComp .leftCode _ ys cur
  have arg := binaryComp .pairCode _ _ ys (unaryComp Lists.size _ ys past)
    (unaryComp .pred _ ys amount)
  exact binaryComp Lists.append _ _ ys past (binaryComp carryDots _ _ ys now arg)

def firstPair (p q : Program 3) (ys : Fin 3 → Term n)
    (e : Proof Δ (.eq (.app p ys) a)) :
    Proof Δ (.eq (fst (.app (pairCode.apply₂ p q) ys)) a) :=
  (mapOne .leftCode (binaryComp .pairCode p q ys e (Proof.refl (.app q ys)))).eqTrans
    (pairFields.left _ _)

def resultDots (s a d u v j z : Term n) :
    Proof Δ (.eq (dots (result s a d u v j z)) (pasted s u a)) := by
  let ys := input u (snd s) (fields a d v j z)
  have old : Proof Δ (.eq (.app (.proj 0) ys) u) := .equation (.proj 0 ys)
  have cur : Proof Δ (.eq (.app (.proj 1) ys) (snd s)) := .equation (.proj 1 ys)
  have f : Proof Δ (.eq (.app (.proj 2) ys) (fields a d v j z)) := .equation (.proj 2 ys)
  have ds := (ternaryComp pasteDots _ _ _ ys old cur (credential (firstField f))).eqTrans
    (dotsEq u s a)
  have board : Proof Δ (.eq (snd (result s a d u v j z))
      (.ternary Trip.pasteBoard u (snd s) (fields a d v j z))) := pairFields.right _ _
  exact (mapOne .leftCode board).eqTrans (firstPair _ _ ys ds)

def oldSlot (a d u v j z : Term n) (h : Proof Δ (slot (dots s) y b)) :
    Proof Δ (slot (dots (result s a d u v j z)) (plus (width u) y) (copy b (width u) (cap a))) :=
  (mapTwo Lists.lookup (resultDots _ _ _ _ _ _ _) (.refl _)).eqTrans
    (suffixSlot (fst u) (mappedSlot carryDot (pair (width u) (cap a)) h))

structure Located (Δ : List (Formula n)) (s y t i b c : Term n) where
  key : Proof Δ (slot (dots s) y b)
  mark : Proof Δ (slot (dots s) t c)
  shape : Marker Δ y i b c

def Located.carry {i : Term n} (h : Located Δ s y t i b c) (a d u v j z : Term n) :
    Located Δ (result s a d u v j z) (plus (width u) y) (plus (width u) t) i
      (copy b (width u) (cap a)) (copy c (width u) (cap a)) :=
  ⟨oldSlot _ _ _ _ _ _ h.key, oldSlot _ _ _ _ _ _ h.mark, h.shape.carry _ _⟩

end TreeScan.Travel

end TimeTravelZF.Aux.Replay.Numeric.Internal
