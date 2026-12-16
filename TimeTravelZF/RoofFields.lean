import TimeTravelZF.RoofPrefix

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}


namespace TreeScan.Travel.Birth
open Script.Scan Grid
variable {s N g h x y t a b c d i j r u v : Term n}

def born (N s t : Term n) := Term.ternary Program.birth N s t
def roof (N s : Term n) := born N s .zero
def count (s : Term n) := size (dots s)
def flag (t : Term n) := Term.ternary .ifZero t .one .zero
def newborn (N s t : Term n) := dot (flag t) (size (fst s)) N (indices (count s))
def fresh (N s : Term n) := newborn N s .zero
def diagram (s : Term n) := fst (snd (snd s))
def update (s t : Term n) := Term.ternary Diagram.birthGraph (dots s) (diagram s) t
def controls (s : Term n) := snd (snd (snd s))
def page (N s t : Term n) :=
  pair (snoc (dots s) (newborn N s t)) (pair (update s t) (controls s))

def appendOne : Program 2 :=
  Lists.append.apply₂ (.proj 0) (nodeCode.apply₂ (.proj 1) (constNat 2 0))

def appendEq (g x : Term n) :
    Proof Δ (.eq (.binary appendOne g x) (snoc g x)) := by
  let ys : Fin 2 → Term n := Fin.cases g (Fin.cases x Fin.elim0)
  exact (binaryComp Lists.append (.proj 0) _ ys (.equation (.proj 0 ys))
    (binaryComp .nodeCode (.proj 1) _ ys (.equation (.proj 1 ys)) (numeralEquation ys 0))).eqTrans
      (extendEq _ _).symmEq

def bornEq (N s t : Term n) : Proof Δ (.eq (born N s t)
    (pair (snoc (fst s) (snd s)) (page N s t))) := by
  let ys := input N s t
  have hn : Proof Δ (.eq (.app (.proj 0) ys) N) := .equation (.proj 0 ys)
  have hs : Proof Δ (.eq (.app (.proj 1) ys) s) := .equation (.proj 1 ys)
  have ht : Proof Δ (.eq (.app (.proj 2) ys) t) := .equation (.proj 2 ys)
  have ar := unaryComp .leftCode _ ys hs
  have board := unaryComp .rightCode _ ys hs
  have ds := unaryComp .leftCode _ ys board
  have rest := unaryComp .rightCode _ ys board
  have old := (binaryComp appendOne _ _ ys ar board).eqTrans (appendEq _ _)
  have fl := ternaryComp .ifZero _ _ _ ys ht (numeralEquation ys 1) (numeralEquation ys 0)
  have hist := unaryComp Lists.indices _ ys (unaryComp Lists.size _ ys ds)
  have pt := binaryComp .pairCode _ _ ys fl (binaryComp .pairCode _ _ ys
    (unaryComp Lists.size _ ys ar) (binaryComp .pairCode _ _ ys hn hist))
  have pts := (binaryComp appendOne _ _ ys ds pt).eqTrans (appendEq _ _)
  have graph := ternaryComp Diagram.birthGraph _ _ _ ys ds (unaryComp .leftCode _ ys rest) ht
  exact binaryComp .pairCode _ _ ys old (binaryComp .pairCode _ _ ys pts
    (binaryComp .pairCode _ _ ys graph (unaryComp .rightCode _ ys rest)))

def archive (N s t : Term n) :
    Proof Δ (.eq (fst (born N s t)) (snoc (fst s) (snd s))) :=
  (mapOne .leftCode (bornEq N s t)).eqTrans (pairFields.left _ _)

def board (N s t : Term n) : Proof Δ (.eq (snd (born N s t)) (page N s t)) :=
  (mapOne .rightCode (bornEq N s t)).eqTrans (pairFields.right _ _)

def list (N s t : Term n) :
    Proof Δ (.eq (dots (born N s t)) (snoc (dots s) (newborn N s t))) :=
  (mapOne .leftCode (board N s t)).eqTrans (pairFields.left _ _)

def countNext (N s t : Term n) :
    Proof Δ (.eq (count (born N s t)) (.unary .succ (count s))) :=
  (mapOne Lists.size (list N s t)).eqTrans (length _ _)

def newSlot (N s t : Term n) : Proof Δ (slot (dots (born N s t)) (count s) (newborn N s t)) :=
  (mapTwo Lists.lookup (list N s t) (.refl _)).eqTrans (last _ _)

def oldSlot (N t : Term n) (h : Proof Δ (slot (dots s) i x)) :
    Proof Δ (slot (dots (born N s t)) i x) :=
  (mapTwo Lists.lookup (list N s t) (.refl _)).eqTrans (keep _ h)

end TreeScan.Travel.Birth

end TimeTravelZF.Aux.Replay.Numeric.Internal
