import TimeTravelZF.BoundaryRoofGraph
set_option autoImplicit false
namespace TimeTravelZF.Inaccessible.Deduction
open Arithmetic Arithmetic.Program PRLogic PRA Stopping
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
variable {n : Nat} {Δ : List (Formula n)}
variable {N h s i p t a b : Term n}

namespace Target
open Script.Scan TreeScan TreeScan.Travel.Inputs.Archive
variable {d r x y j : Term n}

open Travel.Grid
open Source (cell)

def indicesNil : Proof Δ (.eq (indices .zero) .zero) :=
  .equation (.recZero (.zero 0) addLast Fin.elim0)

def indicesOne : Proof Δ (.eq (indices .one) (cell .zero .zero)) :=
  (indicesNext .zero).eqTrans ((mapTwo Lists.append indicesNil (.refl _)).eqTrans (Travel.catNil _))

def singletonSize (x : Term n) : Proof Δ (.eq (.unary Lists.size (cell x .zero)) .one) :=
  (sizeCons _ _).eqTrans (mapOne .succ sizeNil)

def historyZero : Proof Δ (.eq (indices (.unary Lists.size .zero)) .zero) :=
  (mapOne Lists.indices sizeNil).eqTrans indicesNil

def firstGraph : Term n := sat .one .zero .zero
def secondGraph : Term n := sat (.unary .succ .one) (.unary .leftCode firstGraph)
  (Travel.cat (.unary .rightCode firstGraph) (cell (pair .zero .one) .zero))

def initialDot (N : Term n) := pair .zero (Source.dot0 (.unary .succ N))
def nextDot (N : Term n) := pair .zero (Source.dot1 (.unary .succ N))
def firstList (N : Term n) := cell (initialDot N) .zero
def firstClosed (N : Term n) := body (firstList N) firstGraph .zero (pair N .zero)
def firstArchive (N : Term n) := cell (emptyBody N) .zero
def link01 : Term n := cell (pair .zero .one) .zero
def secondClosed (N : Term n) := body (cell (initialDot N) (cell (nextDot N) .zero))
  secondGraph link01 (pair N .zero)

def firstDotEq (N : Term n) :
    Proof Δ (.eq (stamp (.unary .succ N) .zero .zero .one) (initialDot N)) :=
  mapTwo .pairCode (.refl _) (mapTwo .pairCode (.refl _)
    (mapTwo .pairCode sizeNil (mapTwo .pairCode (.refl _) historyZero)))

def secondDotEq (N : Term n) :
    Proof Δ (.eq (stamp (.unary .succ N) (firstArchive N) (firstList N) .one) (nextDot N)) :=
  mapTwo .pairCode (.refl _) (mapTwo .pairCode (.refl _)
    (mapTwo .pairCode (singletonSize _) (mapTwo .pairCode (.refl _)
      ((mapOne Lists.indices (singletonSize _)).eqTrans indicesOne))))

def firstGraphEq :
    Proof Δ (.eq (graphStep .zero Source.graph0
      (.ternary Diagram.birthEdges .zero (.unary .rightCode Source.graph0) .zero)) firstGraph) := by
  have empty := (oldUpper (Δ := Δ) .zero (.unary .rightCode Source.graph0)).eqTrans
    ((mapTwo Machine.toSlot historyZero sizeNil).eqTrans (Travel.mappedNil .pairCode _))
  exact mapThree Diagram.saturate (mapOne .succ sizeNil) (pairFields.left _ _)
    ((mapTwo Lists.append (pairFields.right _ _) empty).eqTrans (Travel.catNil _))

def secondGraphEq (N : Term n) :
    Proof Δ (.eq (graphStep (firstList N) firstGraph
      (.ternary Diagram.birthEdges (firstList N) (.unary .rightCode firstGraph) .zero)) secondGraph) := by
  have len := singletonSize (Δ := Δ) (initialDot N)
  have one := (mapOne Lists.indices len).eqTrans indicesOne
  have edges := (oldUpper (firstList N) (.unary .rightCode firstGraph)).eqTrans
    ((mapTwo Machine.toSlot one len).eqTrans ((Travel.mappedCons .pairCode .zero .zero .one).eqTrans
      (mapTwo .nodeCode (.refl _) (Travel.mappedNil .pairCode _))))
  exact mapThree Diagram.saturate (mapOne .succ len) (.refl _)
    (mapTwo Lists.append (.refl _) edges)

def firstClosedEq (N : Term n) : Proof Δ (.eq (firstBody N) (firstClosed N)) := by
  have h := roofGraphAt (Δ := Δ) (.unary .succ N) .zero .zero Source.graph0 .zero (pair N .zero)
    .zero .zero flatNil (.inr ⟨.inl (neOne (.refl .zero)),.refl _⟩)
  have ds := (Travel.catNil (cell (stamp (.unary .succ N) .zero .zero .one) .zero) (Δ := Δ)).eqTrans
    (mapTwo .nodeCode (firstDotEq N) (.refl _))
  exact h.eqTrans (mapTwo .pairCode ds (mapTwo .pairCode firstGraphEq
    (mapTwo .pairCode (Travel.catNil _) (.refl _))))

def secondClosedEq (N : Term n) :
    Proof Δ (.eq (closedRoof (.unary .succ N) (firstArchive N) (firstClosed N) .one)
      (secondClosed N)) := by
  have ok : Proof Δ (flat (firstList N)) :=
    flatEq (Travel.catNil _) (flatAdd flatNil (Source.dot0 (.unary .succ N)))
  have len := singletonSize (Δ := Δ) (initialDot N)
  have markOk : Proof Δ (.eq (mark (firstList N)) link01) :=
    mapTwo .nodeCode (mapTwo .pairCode ((mapOne .pred len).eqTrans (predSucc _)) len) (.refl _)
  have h := roofGraphAt (.unary .succ N) (firstArchive N) (firstList N) firstGraph .zero
    (pair N .zero) .one link01 ok (.inl ⟨.refl _,.refl _,markOk⟩)
  exact h.eqTrans (mapTwo .pairCode ((Travel.catCons _ _ _).eqTrans
    (mapTwo .nodeCode (.refl _) ((Travel.catNil _).eqTrans
      (mapTwo .nodeCode (secondDotEq N) (.refl _)))))
    (mapTwo .pairCode (secondGraphEq N) (mapTwo .pairCode (Travel.catNil _) (.refl _))))
def normalized (N : Term n) :=
  pair (cell (emptyBody N) (cell (firstClosed N) .zero)) (secondClosed N)

def normalEq (N : Term n) : Proof Δ (.eq (seeded N) (normalized N)) := by
  let M := Term.unary .succ N
  have p : Proof Δ (.eq (firstPages N) (firstArchive N)) := Travel.catNil _
  have b := firstClosedEq (Δ := Δ) N
  have spec := mapTwo .pairCode (.refl (.zero : Term n)) (mapTwo .pairCode (.refl .one)
    (mapTwo (Machine.upperEdges 0) b (.refl .zero)))
  have move := mapThree (Machine.commitCode 0) (.refl M) (mapTwo .pairCode p b)
    (mapTwo .pairCode (.refl .one) spec)
  have eq := (commitRoof M (firstPages N) (firstBody N) .one).symmEq.eqTrans
    (move.eqTrans (commitRoof M (firstArchive N) (firstClosed N) .one))
  exact eq.eqTrans (mapTwo .pairCode ((Travel.catCons _ _ _).eqTrans
    (mapTwo .nodeCode (.refl _) (Travel.catNil _))) (secondClosedEq N))

def opening (N : Term n) :
    Proof Δ (.eq (boards.beginAt N) (.unary .succ (normalized N))) :=
  (seedEq N).eqTrans (mapOne .succ (normalEq N))

end Target

end TimeTravelZF.Inaccessible.Deduction
