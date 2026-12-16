import TimeTravelZF.TripFields

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}


namespace TreeScan.Travel
open Script.Scan Arithmetic.Program.Batch
variable {s N x z y t j a b c d u v w : Term n}
variable {xs : Fin 3 → Term n} {p q r : Program 3}

/-- The result is the success code for the updated state, with the old
archive and the board computed by the executable paste operation. -/
def execute (h : Guards Δ N s x z y t j a b c d u v w) :
    Proof Δ (.eq (.ternary Trip.program N s (fields x z y t j))
      (.unary .succ (result s a d u v j z))) := by
  let ys := input N s (fields x z y t j)
  have hn : Proof Δ (.eq (.app (.proj 0) ys) N) := .equation (.proj 0 ys)
  have hs : Proof Δ (.eq (.app (.proj 1) ys) s) := .equation (.proj 1 ys)
  have f : Proof Δ (.eq (.app (.proj 2) ys) (fields x z y t j)) := .equation (.proj 2 ys)
  have hx := firstField f
  have hz := firstField (secondField f)
  have hy := firstField (secondField (secondField f))
  have ht := firstField (secondField (secondField (secondField f)))
  have hj := secondField (secondField (secondField (secondField f)))
  have archive := unaryComp .leftCode _ ys hs
  have now := unaryComp .rightCode _ ys hs
  have ds := unaryComp .leftCode _ ys now
  have key := (binaryComp Lists.lookup _ _ ys ds hx).eqTrans h.key
  have upper := (binaryComp Lists.lookup _ _ ys ds hz).eqTrans h.upper
  have first := (binaryComp Lists.lookup _ _ ys ds hy).eqTrans h.first
  have mark := (binaryComp Lists.lookup _ _ ys ds ht).eqTrans h.mark
  have ha := value key
  have hb := value upper
  have hc := value first
  have hd := value mark
  have mates := join (join ((ternaryComp Lists.companionTest _ _ _ ys hx ha hb).eqTrans h.left)
    ((unaryComp .leftCode _ ys hc).eqTrans h.roof))
    ((ternaryComp Lists.companionTest _ _ _ ys hy hc hd).eqTrans h.right)
  have tickAt := unaryComp .leftCode _ ys (unaryComp .rightCode _ ys hd)
  have hist := unaryComp .rightCode _ ys (unaryComp .rightCode _ ys (unaryComp .rightCode _ ys hd))
  have past := (binaryComp Lists.lookup _ _ ys archive tickAt).eqTrans h.past
  have hu := value past
  have pivot := (binaryComp Lists.lookup _ _ ys (unaryComp .leftCode _ ys hu) hj).eqTrans h.pivot
  have image := (binaryComp Lists.lookup _ _ ys hist hj).eqTrans h.image
  have hv := value pivot
  have hw := value image
  have rel := unaryComp .leftCode _ ys (unaryComp .leftCode _ ys (unaryComp .rightCode _ ys now))
  have ident := (binaryComp Lists.member _ _ ys rel (binaryComp .pairCode _ _ ys hw hx)).eqTrans
    h.identified
  have admissible := join (positive (credential ha) h.paid)
    (join (equal ((credential hv).eqTrans h.full) hn) ident)
  have args := binaryComp .pairCode _ _ ys ha (binaryComp .pairCode _ _ ys hd
    (binaryComp .pairCode _ _ ys hv (binaryComp .pairCode _ _ ys hj hz)))
  have out := unaryComp .succ _ ys (binaryComp .pairCode _ _ ys archive
    (ternaryComp Trip.pasteBoard _ _ _ ys hu now args))
  exact acceptRead key (acceptRead upper (acceptRead first (acceptRead mark
    (Orient.selectYes mates (acceptRead past (acceptRead pivot (acceptRead image
      (Orient.selectYes admissible out))))))))

end TreeScan.Travel

end TimeTravelZF.Aux.Replay.Numeric.Internal
