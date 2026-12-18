import TimeTravelZF.BoundaryCarry
set_option autoImplicit false
namespace TimeTravelZF.Inaccessible.Deduction.Sequence
open Arithmetic Arithmetic.Program PRLogic PRA Stopping
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal Script.Scan TreeScan Travel.Birth Zero.PR
variable {n : Nat} {Δ : List (Formula n)} {N s t a b c p x y i j k : Term n} {rel : Program 3}
namespace Paste
open Travel View Journey
variable {z d u v w m r l g : Term n}
open Travel.Anchor
variable {ys : Fin 3 → Term n}

structure InputsAt (Δ : List (Formula n)) (ys : Fin 3 → Term n)
    (s m r a d u v j z : Term n) where
  past : Proof Δ (.eq (.app Machine.Trip.past ys) (pane u r))
  now : Proof Δ (.eq (.app Machine.Trip.now ys) (pane (snd s) m))
  arg : Proof Δ (.eq (.app (.proj 2) ys)
    (fields (Journey.lifted a) (Journey.lifted d) (Journey.lifted v) j z))


def downList (u m : Term n) :
    Proof Δ (.eq (.unary Machine.Trip.down (pane u m)) (pastDown u)) := by
  let ys : Fin 1 → Term n := Fin.cases (pane u m) Fin.elim0
  have e : Proof Δ (.eq (.app .rightCode ys)
      (pair (fst (snd u)) (pair m (snd (snd u))))) := pairFields.right _ _
  exact unaryComp .rightCode _ ys (Target.left e)

def countList (u m : Term n) :
    Proof Δ (.eq (.unary Machine.Trip.count (pane u m)) (width u)) := by
  let ys : Fin 1 → Term n := Fin.cases (pane u m) Fin.elim0
  have e : Proof Δ (.eq (.app .leftCode ys) (raised (fst u))) := pairFields.left _ _
  exact (unaryComp Lists.size _ ys e).eqTrans (mappedSize _ _ _)

namespace InputsAt
variable (h : InputsAt Δ ys s m r a d u v j z)
include h

def offset : Proof Δ (.eq (.app Machine.Trip.offset ys) (width u)) :=
  (unaryComp Machine.Trip.count _ ys h.past).eqTrans (countList _ _)

def relations (f : Program 1) (l : Proof Δ (.eq (.unary f (pane u r)) x))
    (q : Proof Δ (.eq (.unary f (pane (snd s) m)) y)) :
    Proof Δ (.eq (.app (Machine.Trip.relations 0 f) ys) (cat x (.binary shiftedEdges y (width u)))) :=
  binaryComp Lists.append _ _ ys ((unaryComp f _ ys h.past).eqTrans l)
    ((binaryComp (Machine.Trip.shifted 0 true) _ _ ys ((unaryComp f _ ys h.now).eqTrans q)
      h.offset).eqTrans (edges _ _))

def bridge : Proof Δ (.eq (.app (Machine.Trip.bridgeCode 0) ys)
    (column (Grid.indices (width u)) (plus (width u) z))) := by
  have e := secondField (secondField (secondField (secondField h.arg)))
  have level := (binaryComp (Machine.level 0) _ _ ys h.now e).eqTrans
    (Target.levelEq (flatRaised _) _ _)
  have region := (binaryComp (Machine.region 0) _ _ ys h.past level).eqTrans
    ((Target.regionEq (flatRaised _) _).eqTrans (mapOne Lists.indices (mappedSize _ _ _)))
  have idx := (binaryComp (Machine.Trip.shift 0) _ _ ys e h.offset).eqTrans (shiftAt _ _)
  exact (binaryComp Machine.toSlot _ _ ys region idx).eqTrans
    (Target.intoLaw.prove Target.intoRules _ _ .zero).symmEq

def arrows : Proof Δ (.eq (.app (Machine.Trip.arrowsCode 0) ys) (combined s u z)) :=
  binaryComp Lists.append _ _ ys (h.relations Machine.Trip.down (downList _ _) (downList _ _))
    h.bridge

def param : Proof Δ (.eq (.app (Machine.Trip.paramCode 0) ys)
    (.binary Lists.zipEdges (Travel.history v) (shift (Travel.history a) (width u)))) := by
  have key := (unaryComp Machine.Trip.history _ ys (firstField h.arg)).eqTrans (historyEq _)
  have pivot := (unaryComp Machine.Trip.history _ ys
    (firstField (secondField (secondField h.arg)))).eqTrans (historyEq _)
  exact binaryComp Lists.zipEdges _ _ ys pivot
    ((binaryComp (Machine.Trip.slots 0) _ _ ys key h.offset).eqTrans (shiftList _ _))

def lower : Proof Δ (.eq (.app (Machine.Trip.lowerCode 0) ys)
    (.ternary Trip.lower u (Travel.history d) j)) := by
  have len := (unaryComp (Machine.width 0) _ ys h.past).eqTrans (View.Insert.width _ _)
  have hist := (unaryComp Machine.Trip.history _ ys (firstField (secondField h.arg))).eqTrans
    (historyEq _)
  have es := binaryComp Lists.zipEdges _ _ ys (unaryComp Lists.indices _ ys len) hist
  have arg := binaryComp .pairCode _ _ ys
    ((unaryComp Machine.Trip.down _ ys h.past).eqTrans (downList _ _))
    (firstField (secondField (secondField (secondField h.arg))))
  have selection := binaryComp (Lists.selectBy Machine.Trip.lowerTest) _ _ ys es arg
  exact (binaryComp (Machine.Trip.shifted 0 false) _ _ ys selection h.offset).eqTrans
    ((half _ _).eqTrans (Agreement.lowerEq _ _ _).symmEq)

def glue : Proof Δ (.eq (.app (Machine.Trip.glueCode 0) ys) (Agreement.raw s a d u v j)) :=
  binaryComp Lists.append _ _ ys (binaryComp Lists.append _ _ ys
    (h.relations Machine.Trip.same (sameList _ _) (sameList _ _)) h.param) h.lower

end InputsAt
end Paste

end TimeTravelZF.Inaccessible.Deduction.Sequence
