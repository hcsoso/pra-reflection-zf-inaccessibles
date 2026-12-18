import TimeTravelZF.BoundaryPages
set_option autoImplicit false
namespace TimeTravelZF.Inaccessible.Deduction.Sequence
open Arithmetic Arithmetic.Program PRLogic PRA Stopping
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal Script.Scan TreeScan Travel.Birth Zero.PR
variable {n : Nat} {Δ : List (Formula n)} {N s t a b c p x y i j k : Term n} {rel : Program 3}
namespace Journey
open Travel View
variable {z d u v w m r l : Term n} {xs : Fin 3 → Term n} {f q : Program 3}

def addr (x z t j : Term n) := pair x (pair z (pair t j))

def pastBoard (p d u : Term n) := pane u (pageMarks p (Travel.stamp d))

def copied (s p m a d u v j z : Term n) :=
  Term.ternary (Machine.Trip.pasteCode 0) (pastBoard p d u) (matchingBoard s m)
    (fields (lifted a) (lifted d) (lifted v) j z)

def execute (guard : Guards Δ N s x z y t j a b c d u v w)
    (past : Proof Δ (View.pages (fst s) p))
    (mark : Proof Δ (mem m (pair x z)))
    (time : Proof Δ (.eq (Travel.stamp v) (Travel.stamp a))) :
    Proof Δ (.eq (.ternary (Machine.travelCode 0) (.unary .succ N) (pair p (matchingBoard s m))
      (addr x z t j)) (.unary .succ (pair p (copied s p m a d u v j z)))) := by
  let ys := input (.unary .succ N) (pair p (matchingBoard s m)) (addr x z t j)
  have hn : Proof Δ (.eq (.app (.proj 0) ys) (.unary .succ N)) := .equation (.proj 0 ys)
  have hs : Proof Δ (.eq (.app (.proj 1) ys) (pair p (matchingBoard s m))) := .equation (.proj 1 ys)
  have f : Proof Δ (.eq (.app Machine.arg ys) (addr x z t j)) := .equation (.proj 2 ys)
  have hx := firstField f
  have hz := firstField (secondField f)
  have ht := firstField (secondField (secondField f))
  have hj := secondField (secondField (secondField f))
  have archive := firstField hs
  have now := secondField hs
  have edge := (binaryComp Lists.member _ _ ys
    ((unaryComp Machine.Trip.readMarks _ ys now).eqTrans (markList (snd s) m))
    (binaryComp .pairCode _ _ ys hx hz)).eqTrans mark
  have key := (binaryComp (Machine.ordinary 0) _ _ ys now hx).eqTrans
    (liftedSlot (u := snd s) m guard.key)
  have ticket := (binaryComp (Machine.ordinary 0) _ _ ys now ht).eqTrans
    (liftedSlot (u := snd s) m guard.mark)
  have ha := value key
  have hd := value ticket
  have roof := (unaryComp Machine.Trip.flag _ ys hd).eqTrans
    ((flagEq d).eqTrans (marker guard.right).1)
  have tick := (unaryComp Machine.Trip.tick _ ys hd).eqTrans (ticketEq d)
  have hist := (unaryComp Machine.Trip.history _ ys hd).eqTrans (historyEq d)
  have page := (binaryComp Lists.lookup _ _ ys archive tick).eqTrans (pageSlot past guard.past)
  have hu := value page
  have pivot := (binaryComp (Machine.ordinary 0) _ _ ys hu hj).eqTrans
    (liftedSlot (pageMarks p (Travel.stamp d)) guard.pivot)
  have image := (binaryComp Lists.lookup _ _ ys hist hj).eqTrans guard.image
  have hv := value pivot
  have hw := value image
  have pos := positive ((unaryComp Machine.Trip.credit _ ys ha).eqTrans (creditEq a)) (.succNotZero _)
  have full := equal ((unaryComp Machine.Trip.credit _ ys hv).eqTrans
    ((creditEq v).eqTrans (mapOne .succ guard.full))) hn
  have ident := (binaryComp Lists.member _ _ ys
    ((unaryComp Machine.Trip.same _ ys now).eqTrans (sameList (snd s) m))
    (binaryComp .pairCode _ _ ys hw hx)).eqTrans guard.identified
  have born := equal ((unaryComp Machine.Trip.tick _ ys hv).eqTrans ((ticketEq v).eqTrans time))
    ((unaryComp Machine.Trip.tick _ ys ha).eqTrans (ticketEq a))
  have conditions := join pos (join full (join ident born))
  have data := binaryComp .pairCode _ _ ys ha (binaryComp .pairCode _ _ ys hd
    (binaryComp .pairCode _ _ ys hv (binaryComp .pairCode _ _ ys hj hz)))
  have out := unaryComp .succ _ ys (binaryComp .pairCode _ _ ys archive
    (ternaryComp (Machine.Trip.pasteCode 0) _ _ _ ys hu now data))
  exact Orient.selectYes edge (acceptRead key (acceptRead ticket (Orient.selectYes roof
    (acceptRead page (acceptRead pivot (acceptRead image (Orient.selectYes conditions out)))))))
end Journey

end TimeTravelZF.Inaccessible.Deduction.Sequence
