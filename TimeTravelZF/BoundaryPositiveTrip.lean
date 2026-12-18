import TimeTravelZF.BoundarySeriesEdges
set_option autoImplicit false
namespace TimeTravelZF.Inaccessible.Deduction.Permanent
open Arithmetic Arithmetic.Program PRLogic PRA Stopping
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal Script.Scan TreeScan
open TreeScan.Travel TreeScan.Travel.Grid
variable {n k : Nat} {Δ : List (Formula n)} {b i j x y d a g c : Term n}

variable {N p u v s t r m : Term n}
open Target (packed savedPage runBatch)
open Source (cell)

namespace Return
open Sequence.Journey (addr)
variable {z w q : Term n}

def ordinary (k : Nat) (b x a : Term n) := Formula.eq (.binary (Machine.ordinary k) b x) (.unary .succ a)
def same (b x y : Term n) := mem (fst (fst (snd b))) (pair x y)
def tick (a : Term n) := Term.unary Machine.Trip.tick a
def history (a : Term n) := Term.unary Machine.Trip.history a
def credit (a : Term n) := Term.unary Machine.Trip.credit a
def copied (k : Nat) (b a d u v j z : Term n) :=
  Term.ternary (Machine.Trip.pasteCode k) u b (fields a d v j z)

/-- The pivot is read from the marker's archived page. The image is
read independently from its history. Both reads must succeed. -/
structure Guards (Δ : List (Formula n)) (k : Nat) (N p b x z t j a d u v w : Term n) where
  companion : Proof Δ (mem (companions b) (pair x z))
  key : Proof Δ (ordinary k b x a)
  marker : Proof Δ (ordinary k b t d)
  roof : Proof Δ (.eq (.unary Machine.Trip.flag d) .one)
  past : Proof Δ (slot p (tick d) u)
  pivot : Proof Δ (ordinary k u j v)
  image : Proof Δ (slot (history d) j w)
  positive : Proof Δ (nonzeroTerm (credit a))
  full : Proof Δ (.eq (credit v) N)
  identified : Proof Δ (same b w x)
  time : Proof Δ (.eq (tick v) (tick a))

def marksEq (b : Term n) :
    Proof Δ (.eq (.unary Machine.Trip.readMarks b) (companions b)) := by
  let ys : Fin 1 → Term n := Fin.cases b Fin.elim0
  exact unaryComp .leftCode _ ys (unaryComp .rightCode .rightCode ys (.refl _))

def sameEq (b : Term n) :
    Proof Δ (.eq (.unary Machine.Trip.same b) (fst (fst (snd b)))) := by
  let ys : Fin 1 → Term n := Fin.cases b Fin.elim0
  exact unaryComp .leftCode _ ys (unaryComp .leftCode .rightCode ys (.refl _))

def execute (guard : Guards Δ k N p b x z t j a d u v w) :
    Proof Δ (.eq (.ternary (Machine.travelCode k) N (pair p b) (addr x z t j))
      (.unary .succ (pair p (copied k b a d u v j z)))) := by
  let ys := input N (pair p b) (addr x z t j)
  have hn : Proof Δ (.eq (.app (.proj 0) ys) N) := .equation (.proj 0 ys)
  have hs : Proof Δ (.eq (.app (.proj 1) ys) (pair p b)) := .equation (.proj 1 ys)
  have f : Proof Δ (.eq (.app Machine.arg ys) (addr x z t j)) := .equation (.proj 2 ys)
  have hx := Target.left f
  have hz := Target.left (Target.right f)
  have ht := Target.left (Target.right (Target.right f))
  have hj := Target.right (Target.right (Target.right f))
  have archive := Target.left hs
  have now := Target.right hs
  have edge := (binaryComp Lists.member _ _ ys
    ((unaryComp Machine.Trip.readMarks _ ys now).eqTrans (marksEq b))
    (binaryComp .pairCode _ _ ys hx hz)).eqTrans guard.companion
  have key := (binaryComp (Machine.ordinary k) _ _ ys now hx).eqTrans guard.key
  have ticket := (binaryComp (Machine.ordinary k) _ _ ys now ht).eqTrans guard.marker
  have ha := value key
  have hd := value ticket
  have roof := (unaryComp Machine.Trip.flag _ ys hd).eqTrans guard.roof
  have page := (binaryComp Lists.lookup _ _ ys archive
    (unaryComp Machine.Trip.tick _ ys hd)).eqTrans guard.past
  have hu := value page
  have pivot := (binaryComp (Machine.ordinary k) _ _ ys hu hj).eqTrans guard.pivot
  have image := (binaryComp Lists.lookup _ _ ys (unaryComp Machine.Trip.history _ ys hd) hj).eqTrans guard.image
  have hv := value pivot
  have hw := value image
  have pos := positive (unaryComp Machine.Trip.credit _ ys ha) guard.positive
  have full := equal ((unaryComp Machine.Trip.credit _ ys hv).eqTrans guard.full) hn
  have ident := (binaryComp Lists.member _ _ ys
    ((unaryComp Machine.Trip.same _ ys now).eqTrans (sameEq b))
    (binaryComp .pairCode _ _ ys hw hx)).eqTrans guard.identified
  have born := equal ((unaryComp Machine.Trip.tick _ ys hv).eqTrans guard.time)
    (unaryComp Machine.Trip.tick _ ys ha)
  have conditions := join pos (join full (join ident born))
  have data := binaryComp .pairCode _ _ ys ha (binaryComp .pairCode _ _ ys hd
    (binaryComp .pairCode _ _ ys hv (binaryComp .pairCode _ _ ys hj hz)))
  have out := unaryComp .succ _ ys (binaryComp .pairCode _ _ ys archive
    (ternaryComp (Machine.Trip.pasteCode k) _ _ _ ys hu now data))
  exact Orient.selectYes edge (acceptRead key (acceptRead ticket (Orient.selectYes roof
    (acceptRead page (acceptRead pivot (acceptRead image (Orient.selectYes conditions out)))))))

def extend (prev : Proof Δ (.eq (resultAt k N s) (.unary .succ (pair p b))))
    (guard : Guards Δ k N p b x z t j a d u v w) :
    Proof Δ (.eq (resultAt k N (addMove k s .travel (addr x z t j)))
      (.unary .succ (pair p (copied k b a d u v j z)))) :=
  advance .travel prev (execute guard)
end Return
end TimeTravelZF.Inaccessible.Deduction.Permanent
