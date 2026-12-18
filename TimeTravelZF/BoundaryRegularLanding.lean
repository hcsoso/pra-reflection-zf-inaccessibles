import TimeTravelZF.BoundaryOrdinaryRoute
set_option autoImplicit false
namespace TimeTravelZF.Inaccessible.Deduction.Permanent
open Arithmetic Arithmetic.Program PRLogic PRA Stopping
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal Script.Scan TreeScan
open TreeScan.Travel TreeScan.Travel.Grid
variable {n k : Nat} {Δ : List (Formula n)} {b i j x y d a g c : Term n}

variable {N p u v s t r m : Term n}
open Target (packed savedPage runBatch)
open Source (cell)

namespace Merge
variable {z w q : Term n}

open Sequence.Journey (addr)
variable {l o f h : Term n}

namespace Reserve
variable {A B C D E F L H J : Term n}

namespace History
variable {R S : Term n}

namespace Generate
variable {policy : Program 3}

namespace Command
variable {cfg : Header n} {src : Row n} {e : Term n}

namespace Regularity
variable {driver : Program 3} {X Y Z I : Term n}

open Travel.Agreement.ProofTree.Depth.Ledger

/-- The reset after a return only rewrites the controls. Both the
intermediate and the final state have these same dots and graph. -/
structure Landing (Δ : List (Formula n)) (k : Nat) (u b q t : Term n) where
  dots : Proof Δ (.eq (fst t) (fst (output k u b q)))
  graph : Proof Δ (.eq (parts t) (parts (output k u b q)))

def landed (eq : Proof Δ (.eq t (output k u b q))) : Landing Δ k u b q t :=
  ⟨mapOne .leftCode eq,mapOne .leftCode (mapOne .rightCode eq)⟩

def Landing.reset (land : Landing Δ k u b q t)
    (eq : Proof Δ (.eq s (Frame.refilled N t x))) : Landing Δ k u b q s :=
  ⟨(leftField eq).eqTrans land.dots,(leftField (rightField eq)).eqTrans land.graph⟩

def Landing.widthEq (land : Landing Δ k u b q t) :
    Proof Δ (.eq (width k t) (width k (joined k u b q))) :=
  (Permanent.widthEq _ _).eqTrans ((mapTwo .add (.refl _) (mapOne Lists.size land.dots)).eqTrans
    ((Permanent.widthEq _ _).symmEq.eqTrans (mapOne (Machine.width k)
      (restoreEq k b q (PairRange.allPairs (controls u)).symmEq)) |>.eqTrans
        (restoredWidth _ _ _ _ _ _).symmEq))

def Landing.ordinary (land : Landing Δ k u b q t)
    (hit : Proof Δ (Return.ordinary k (output k u b q) x a)) :
    Proof Δ (Return.ordinary k t x a) := by
  have le := ordinaryBound hit
  exact (Return.readEq _ le).eqTrans ((mapTwo Lists.lookup land.dots (.refl _)).eqTrans
    ((Return.readEq _ le).symmEq.eqTrans hit))

def Landing.left (land : Landing Δ k u b q t) (hx : Proof Δ (inBoard k u x)) :
    Proof Δ (inBoard k t x) :=
  replaceBound land.widthEq.symmEq (.refl _) (leftBound b q hx)

def Landing.right (land : Landing Δ k u b q t) (hx : Proof Δ (inBoard k b x)) :
    Proof Δ (inBoard k t (image k u x)) :=
  replaceBound land.widthEq.symmEq (.refl _) (rightBound u q hx)

def Landing.sameEq (land : Landing Δ k u b q t) :
    Proof Δ (.eq (fst (parts t)) (eqPart (width k (joined k u b q)) (glued k u b q))) :=
  (mapOne .leftCode (land.graph.eqTrans ((diagramEq _ _ _ _).eqTrans
    (Permanent.closeEq _ _ _ _)))).eqTrans (satEq _ _ _)

def Landing.copySame (land : Landing Δ k u b (fields a d v r y) t)
    (hx : Proof Δ (inBoard k b X)) (hz : Proof Δ (inBoard k b Z))
    (old : Proof Δ (Return.same b X Z)) :
    Proof Δ (Return.same t (image k u X) (image k u Z)) :=
  changeMem land.sameEq (glueStep (rightBound _ _ hx) (rightBound _ _ hz)
    (rightLink k u a d v r y old))

/-- The saved and incoming representatives for the domain need not
coincide with the point stored in the seal's history. -/
structure Domain (Δ : List (Formula n)) (k : Nat) (u b a v I A B : Term n) where
  saved : Proof Δ (inBoard k u A)
  current : Proof Δ (inBoard k b B)
  left : Proof Δ (Travel.slot (Return.history v) I A)
  right : Proof Δ (Travel.slot (Return.history a) I B)

def Domain.link (dom : Domain Δ k u b a v I A B) (d r y : Term n) :
    Proof Δ (mem (glued k u b (fields a d v r y)) (pair A (image k u B))) :=
  changeMem (links _ _ _ _ _ _ _ _) (catLeft _ (catRight _ (parameterHit k u dom.left dom.right)))

def Landing.edge (land : Landing Δ k u b (fields a d v r y) t)
    (dom : Domain Δ k u b a v I A B) (hz : Proof Δ (inBoard k b Z))
    (edge : Proof Δ (mem (down b) (pair Z B))) :
    Proof Δ (mem (down t) (pair (image k u Z) A)) := by
  let q := fields a d v r y
  have graph := land.graph.eqTrans ((diagramEq _ _ _ _).eqTrans (Permanent.closeEq _ _ _ _))
  exact changeMem (mapOne .rightCode graph)
    (mixed (rightBound u q hz) (rightBound u q dom.current) (leftBound b q dom.saved)
      (catLeft _ (rightArrow k u q edge)) (dom.link d r y))

def Landing.realign (land : Landing Δ k u b (fields a d v r y) t)
    (dom : Domain Δ k u b a v I A B) (hx : Proof Δ (inBoard k b X))
    (old : Proof Δ (Return.same b X B)) :
    Proof Δ (Return.same t (image k u X) A) := by
  let q := fields a d v r y
  let len := width k (joined k u b q)
  let graph := glued k u b q
  have ha := leftBound b q dom.saved
  have hb := rightBound u q dom.current
  have rev := changeMem (Grid.closeEq len (Grid.address Grid.glue len graph))
    (through hb ha (Grid.edge hb ha (Travel.Agreement.reverse (dom.link d r y))) len)
  have fwd := glueStep (rightBound u q hx) hb (rightLink k u a d v r y old)
  have closed : Proof Δ (Floyd.closed len (eqPart len graph)) := Floyd.completed _ _
  exact changeMem land.sameEq (Floyd.compose closed (rightBound u q hx) hb ha hb fwd rev)

end Regularity
end Command
end Generate
end History
end Reserve
end Merge
end TimeTravelZF.Inaccessible.Deduction.Permanent
