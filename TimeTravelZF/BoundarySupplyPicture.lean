import TimeTravelZF.BoundarySupplyColor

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

namespace Launch
variable {driver : Program 3}

namespace BankSeed
variable {X W I U V : Term n}

namespace Numerals
variable {M : Term n}

namespace Batch
variable {P Q : Term n}

namespace Supply
open Travel.Agreement Travel.Agreement.ProofTree.Depth
open TreeScan.Library (Site Reach)
open TreeScan.Library.Encode (code val)
open Source.Quote (num)
variable {pc xs : Term n} {idx depth nums : Nat} {term : Aux.Num} {Γ : Aux.Ctx}
variable {PC EnvCode Values fallback : Program 3}

namespace Projection
open Travel.Agreement.ProofTree
open Prefix.Check (entries body project)
open Inputs.Archive
variable {ar log raw : Term n}


def lookup (pages : Proof Δ (.eq (fst s) (archive k p))) (hit : Proof Δ (Travel.slot p i u)) :
    Proof Δ (Travel.slot (fst s) i (body k u)) :=
  (mapTwo Lists.lookup pages (.refl _)).eqTrans
    ((mappedSlot (pageReader k) .zero hit).eqTrans (mapOne .succ (pageEq k u)))

def link (ds : Proof Δ (.eq (Travel.dots s) (entries k b)))
    (h : Proof Δ (Identity.link k u b x y)) : Proof Δ (Color.link s (body k u) x y) := by
  have l := Proof.conjLeft h
  have r := Proof.conjLeft (Proof.conjRight h)
  have eq : Proof Δ (.eq (fst (body k u)) (entries k u)) := pairFields.left _ _
  have left := (Inputs.Archive.points (Δ := Δ) s (body k u)).eqTrans eq
  exact .conjIntro (replaceBound ((mapOne Lists.size eq).eqTrans
    ((View.mappedSize _ _ _).eqTrans (Travel.Birth.rangeSize _))).symmEq (.refl _) l)
    (.conjIntro (replaceBound (countOf ds).symmEq (.refl _) r)
      (related left ds l r (.conjRight (.conjRight h))))

def fromRecord (pages : Proof Δ (.eq (fst s) (archive k p)))
    (ds : Proof Δ (.eq (Travel.dots s) (entries k b)))
    (old : Proof Δ (Identity.Picture.recordAt k p b a)) :
    Proof Δ (Color.Picture.valid s (snd a)) := by
  have tick := Identity.Picture.tickAt (Δ := Δ) a
  have hist := Identity.Picture.histAt (Δ := Δ) a
  have saved := lookup pages (Inputs.available (Proof.conjLeft old))
  have page := (mapTwo getDefault (.refl (fst s)) tick.symmEq).eqTrans (Inputs.value saved)
  have rows : Proof Δ (Identity.Picture.valid k (Env.get p (Return.tick a)) b (Travel.history (snd a))) :=
    (mapTwo (Inputs.check (Identity.Picture.test k)) (mapOne Lists.size hist.symmEq)
      (mapTwo .pairCode (.refl _) (mapTwo .pairCode (.refl _) hist.symmEq))).eqTrans (.conjRight old)
  refine Color.Picture.build (replaceBound (.refl _) (mapOne .succ tick) (Grid.inside saved)) ?_
  intro A i lt
  exact Color.Picture.changePage (PRA.under A page.symmEq)
    (link (PRA.under A ds) (Identity.Picture.read (PRA.under A rows) lt))

def roof (pos : Proof Δ (Inputs.inRange (fst s) .zero)) :
    Proof Δ (Color.Picture.valid s (pair .one .zero)) := by
  have tail : Proof Δ (.eq (snd (pair .one .zero)) .zero) := pairFields.right _ _
  have stamp := (mapOne .leftCode tail).eqTrans leftZero
  have h := (mapOne .rightCode ((mapOne .rightCode tail).eqTrans Target.rightZero)).eqTrans Target.rightZero
  exact .conjIntro (replaceBound (.refl _) (mapOne .succ stamp.symmEq) pos)
    ((mapTwo (Inputs.check Color.Picture.test) ((mapOne Lists.size h).eqTrans sizeNil)
      (.refl _)).eqTrans (Inputs.empty _ _))

def pictures (pages : Proof Δ (.eq (fst s) (archive k p)))
    (ds : Proof Δ (.eq (Travel.dots s) (entries k b)))
    (pos : Proof Δ (Inputs.inRange p .zero))
    (old : Proof Δ (Identity.Picture.all k p b)) : Proof Δ (Color.Picture.all s) := by
  have live := Grid.inside (lookup pages (Inputs.available pos))
  refine Color.Picture.collect ?_
  intro A i hi
  have e := PRA.under A ds
  have pt := pointOf e (x := i) (replaceBound (countOf e) (.refl _) hi)
  let r := Term.binary (Machine.ordinary k) b i
  let Z := Formula.eq r .zero
  let D := Formula.eq r (.unary .succ (.unary .pred r))
  refine casesOf (P := Z) (Q := D) (zeroCases r) ?_ ?_
  · exact Color.Picture.change ((PRA.under Z pt).eqTrans (noDot assumeEq))
      (roof (PRA.under Z (PRA.under A live)))
  · have hit : Proof (D :: A :: Δ) (Return.ordinary k b i (.unary .pred r)) := assumeEq
    exact Color.Picture.change ((PRA.under D pt).eqTrans (hasDot hit))
      (fromRecord (PRA.under D (PRA.under A pages)) (PRA.under D e)
        (Identity.Picture.lookup (PRA.under D (PRA.under A old)) hit))

def board (pages : Proof Δ (.eq (fst s) (archive k p)))
    (pos : Proof Δ (Inputs.inRange p .zero))
    (eq : Proof Δ (.eq (snd s) (body k b)))
    (ok : Proof Δ (Identity.board k p b)) : Proof Δ (Color.Boards.board s) :=
  .conjIntro (coherent (leftField eq) (mapOne .leftCode (leftField (rightField eq))) (.conjLeft ok))
    (pictures pages (leftField eq) pos (.conjRight ok))

end Projection
end Supply
end Batch
end Numerals
end BankSeed
end Launch
end Command
end Generate
end History
end Reserve
end Merge
end TimeTravelZF.Inaccessible.Deduction.Permanent
