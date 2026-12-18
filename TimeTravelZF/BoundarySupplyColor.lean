import TimeTravelZF.BoundarySupplyTree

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
variable {ar log raw : Term n}

def countOf (ds : Proof Δ (.eq (Travel.dots s) (entries k b))) :
    Proof Δ (.eq (Travel.Birth.count s) (width k b)) :=
  (mapOne Lists.size ds).eqTrans ((View.mappedSize _ _ _).eqTrans (Travel.Birth.rangeSize _))

def pointOf (ds : Proof Δ (.eq (Travel.dots s) (entries k b))) (hx : Proof Δ (inBoard k b x)) :
    Proof Δ (.eq (Ledger.point s x) (project k x b)) :=
  Inputs.value ((mapTwo Lists.lookup ds (.refl _)).eqTrans
    ((mappedSlot (Prefix.Check.reader k) b (Travel.Agreement.rangeSlot hx)).eqTrans
      (mapOne .succ (Prefix.Check.readerEq _ _ _))))

def noDot (e : Proof Δ (.eq (.binary (Machine.ordinary k) b x) .zero)) :
    Proof Δ (.eq (project k x b) (pair .one .zero)) :=
  (mapThree .ifZero e (.refl _) (.refl _)).eqTrans (zeroBranch _ _)

def hasDot (e : Proof Δ (Return.ordinary k b x a)) :
    Proof Δ (.eq (project k x b) (snd a)) :=
  (mapThree .ifZero e (.refl _) (.refl _)).eqTrans
    ((succBranch _ _ _).eqTrans (mapOne .rightCode ((mapOne .pred e).eqTrans (predSucc _))))

/-- Boundary colors use the slot as their identifier. Their projected
flag and time are fixed. Ordinary colors encode the level with the flag. -/
def flag (a : Term n) := Term.ternary .ifZero (fst a) .one (snd (.unary .pred (fst a)))
def stamp (a : Term n) := Term.ternary .ifZero (fst a) .zero (Travel.stamp a)

def fields (k : Nat) (b x : Term n) :
    Proof Δ (.conj (.eq (fst (project k x b)) (flag (Identity.atDot k x b)))
      (.eq (Travel.stamp (project k x b)) (stamp (Identity.atDot k x b)))) := by
  let r := Term.binary (Machine.ordinary k) b x
  let A := Formula.eq r .zero
  let B := Formula.eq r (.unary .succ (.unary .pred r))
  refine casesOf (P := A) (Q := B) (zeroCases r) ?_ ?_
  · have e : Proof (A :: Δ) A := assumeEq
    have label : Proof (A :: Δ) (.eq (Identity.atDot k x b) (Identity.fixed x)) :=
      (mapThree .ifZero e (.refl _) (.refl _)).eqTrans (zeroBranch _ _)
    have key := leftField label
    have pt := noDot e
    exact .conjIntro ((leftField pt).eqTrans
      ((mapThree .ifZero key (.refl _) (.refl _)).eqTrans (zeroBranch _ _)).symmEq)
      (((mapOne .leftCode (rightField pt)).eqTrans leftZero).eqTrans
        ((mapThree .ifZero key (.refl _) (.refl _)).eqTrans (zeroBranch _ _)).symmEq)
  · have e : Proof (B :: Δ) (Return.ordinary k b x (.unary .pred r)) := assumeEq
    have label := Identity.raw e
    have key := leftField label
    have pt := hasDot e
    have f := ((mapOne .rightCode ((mapOne .pred key).eqTrans (predSucc _))).eqTrans
      (pairFields.right _ _))
    exact .conjIntro ((mapOne .leftCode pt).eqTrans
      ((mapThree .ifZero key (.refl _) f).eqTrans (succBranch _ _ _)).symmEq)
      ((mapOne .leftCode (mapOne .rightCode pt)).eqTrans
        ((mapThree .ifZero key (.refl _) (leftField (rightField label))).eqTrans
          (succBranch _ _ _)).symmEq)

def related (ds : Proof Δ (.eq (Travel.dots s) (entries k u)))
    (dt : Proof Δ (.eq (Travel.dots t) (entries k b)))
    (hx : Proof Δ (inBoard k u x)) (hy : Proof Δ (inBoard k b y))
    (h : Proof Δ (Identity.agree k u x b y)) : Proof Δ (Ledger.related s x t y) := by
  have l := Inputs.value (Identity.position hx)
  have r := Inputs.value (Identity.position hy)
  have f := (mapOne .leftCode l).symmEq.eqTrans
    ((Proof.conjLeft h).eqTrans (mapOne .leftCode r))
  have tick := (mapOne .leftCode (mapOne .rightCode l)).symmEq.eqTrans
    ((Proof.conjRight h).eqTrans (mapOne .leftCode (mapOne .rightCode r)))
  have a := fields (Δ := Δ) k u x
  have d := fields (Δ := Δ) k b y
  have pl := pointOf ds hx
  have pr := pointOf dt hy
  have fe := mapThree .ifZero f (.refl .one) (mapOne .rightCode (mapOne .pred f))
  have te := mapThree .ifZero f (.refl .zero) tick
  exact .conjIntro (((mapOne .leftCode pl).eqTrans (.conjLeft a)).eqTrans
    (fe.eqTrans ((mapOne .leftCode pr).eqTrans (.conjLeft d)).symmEq))
    (((mapOne .leftCode (mapOne .rightCode pl)).eqTrans (.conjRight a)).eqTrans
      (te.eqTrans ((mapOne .leftCode (mapOne .rightCode pr)).eqTrans (.conjRight d)).symmEq))

def coherent (ds : Proof Δ (.eq (Travel.dots s) (entries k b)))
    (graph : Proof Δ (.eq (Travel.graph s) (fst (parts b))))
    (ok : Proof Δ (Identity.coherent k b)) : Proof Δ (Color.coherent s) := by
  refine Color.change graph (Color.build ?_)
  intro A i j hit
  have h := Identity.read (PRA.under A ok) hit
  have dx := PRA.under A ds
  have x := Proof.conjLeft h
  have y := Proof.conjLeft (Proof.conjRight h)
  exact .conjIntro (replaceBound (countOf dx).symmEq (.refl _) x)
    (.conjIntro (replaceBound (countOf dx).symmEq (.refl _) y)
      (related dx dx x y (.conjRight (.conjRight h))))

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
