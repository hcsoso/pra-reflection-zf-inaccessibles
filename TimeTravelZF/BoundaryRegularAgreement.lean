import TimeTravelZF.BoundaryRegularLanding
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

def reverseStep (hx : Proof Δ (Internal.lower d (.unary .succ x)))
    (hy : Proof Δ (Internal.lower d (.unary .succ y)))
    (edge : Proof Δ (mem g (pair x y))) :
    Proof Δ (mem (eqPart d g) (pair y x)) :=
  changeMem (Grid.closeEq d (Grid.address Grid.glue d g))
    (through hy hx (Grid.edge hy hx (Travel.Agreement.reverse edge)) d)

def alongClass (hx : Proof Δ (Internal.lower d (.unary .succ x)))
    (hz : Proof Δ (Internal.lower d (.unary .succ z)))
    (hit : Proof Δ (mem a (pair x y))) (link : Proof Δ (mem (eqPart d g) (pair y z))) :
    Proof Δ (mem (snd (sat d g a)) (pair x z)) := by
  have self := changeMem (satEq d g a).symmEq (reflexive g a hx)
  exact changeMem ((downEq d g a).eqTrans (Grid.closeEq _ _))
    (through hx hz (Grid.edge hx hz (arrowPass self link hit)) d)

/-- A parameter is read in two histories. Neither read has to return
the representative used in its local formula. -/
structure Parameter (Δ : List (Formula n)) (k : Nat) (u b a v A B : Term n) where
  index : Term n
  saved : Term n
  live : Term n
  reads : Domain Δ k u b a v index saved live
  archived : Proof Δ (inBoard k u A)
  incoming : Proof Δ (inBoard k b B)
  onLeft : Proof Δ (Return.same u saved A)
  onRight : Proof Δ (Return.same b live B)

def Parameter.back (h : Parameter Δ k u b a v A B) (d r y : Term n) :
    let q := fields a d v r y
    Proof Δ (mem (eqPart (width k (joined k u b q)) (glued k u b q)) (pair (image k u B) A)) := by
  let q := fields a d v r y
  let len := width k (joined k u b q)
  let graph := glued k u b q
  have ca := leftBound b q h.archived
  have cb := rightBound u q h.incoming
  have left := leftBound b q h.reads.saved
  have right := rightBound u q h.reads.current
  have first := reverseStep right cb (rightLink k u a d v r y h.onRight)
  have middle := reverseStep left right (h.reads.link d r y)
  have last := glueStep left ca (leftLink k b a d v r y h.onLeft)
  have closed : Proof Δ (Floyd.closed len (eqPart len graph)) := Floyd.completed _ _
  exact Floyd.compose closed cb left ca left (Floyd.compose closed cb right left right first middle) last

def Landing.transferSame (land : Landing Δ k u b (fields a d v r y) t)
    (par : Parameter Δ k u b a v A B) (hx : Proof Δ (inBoard k b X))
    (old : Proof Δ (Return.same b X B)) :
    Proof Δ (Return.same t (image k u X) A) := by
  let q := fields a d v r y
  have hb := rightBound u q par.incoming
  have ha := leftBound b q par.archived
  have hz := rightBound u q hx
  have step := glueStep hz hb (rightLink k u a d v r y old)
  exact changeMem land.sameEq (Floyd.compose (Floyd.completed _ _) hz hb ha hb step (par.back d r y))

def Landing.transferEdge (land : Landing Δ k u b (fields a d v r y) t)
    (par : Parameter Δ k u b a v A B) (hz : Proof Δ (inBoard k b Z))
    (edge : Proof Δ (mem (down b) (pair Z B))) :
    Proof Δ (mem (down t) (pair (image k u Z) A)) := by
  let q := fields a d v r y
  have graph := land.graph.eqTrans ((diagramEq _ _ _ _).eqTrans (Permanent.closeEq _ _ _ _))
  exact changeMem (mapOne .rightCode graph) (alongClass (rightBound u q hz)
    (leftBound b q par.archived) (catLeft _ (rightArrow k u q edge)) (par.back d r y))

def pinReady (eq : Proof Δ (.eq t (output k u b (fields a d v r y))))
    (par : Parameter Δ k u b a v X Y) (hz : Proof Δ (inBoard k b Z))
    (edge : Proof Δ (mem (down b) (pair Z Y)))
    (pin : Proof Δ (.eq (pointer u) (.unary .succ X))) :
    Proof Δ (Frame.mayPin k t (image k u Z)) := by
  have land := landed eq
  have ctl := controlEq (eq.eqTrans (outputEq _ _ _ _))
  have cand := (mapOne .pred ((mapOne .rightCode ctl).eqTrans pin)).eqTrans (predSucc _)
  exact .conjIntro (land.right hz) (.impIntro (PRA.under _
    ((mapTwo Lists.member (.refl _) (mapTwo .pairCode (.refl _) cand)).eqTrans
      (land.transferEdge par hz edge))))

end Regularity
end Command
end Generate
end History
end Reserve
end Merge
end TimeTravelZF.Inaccessible.Deduction.Permanent
