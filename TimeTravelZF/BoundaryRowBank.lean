import TimeTravelZF.BoundaryRowOrder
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

namespace Prefix
variable {P Q Y Z : Term n}

open Travel.Agreement.ProofTree.Depth.Ledger (bank)

def bankPage (k : Nat) (N : Term n) :
    Proof Δ (Travel.slot (log k N) two (before k N)) :=
  (mapTwo Lists.lookup (.refl _) (tickTwo _ _).symmEq).eqTrans (Series.pageLast _ _)

def pageSeries (k : Nat) (M b i : Term n) (h : Nat) (ok : Proof Δ (Travel.slot p t q)) :
    Proof Δ (Travel.slot (Series.logAt k M p b i h) t q) := by
  induction h with
  | zero => exact ok
  | succ _ ih => exact Travel.Birth.old _ ih

def pageSeed (k : Nat) (driver : Program 3) (c a : Term n) :
    Proof Δ (Travel.slot (here k driver (root k c a) .zero).log two (before k (amount c))) := by
  have eq := (zeroEq (Δ := Δ) k (compile k driver) (root k c a)).eqTrans (seedEq _ _ _)
  have start := (mapTwo Lists.lookup (readRoot (Δ := Δ) k c a).log (.refl two)).eqTrans
    (bankPage k (amount c))
  exact (mapTwo Lists.lookup (leftField (leftField (leftField eq))) (.refl _)).eqTrans
    (pageSeries k _ _ _ 4 start)

def pageLive (k : Nat) (rest : Program 3) (p : Term n) :
    Proof Δ (Travel.slot (here k (SourceBudget.leading rest) (SourceBudget.input k p) .one).log
      two (before k (amount (.unary (SourceBudget.fuel k) p)))) := by
  let driver := SourceBudget.leading rest
  let g := SourceBudget.input k p
  let b := (here k driver g .zero).board
  have pos := Ordinary.live (Proof.conjLeft (SourceBudget.startFunds (Δ := Δ) k driver p))
  have plan := roofPlan (k := k) (Δ := Δ) (Command.debit b) (i := .zero) (fitOfGap (zeroAdd _))
  have cmd : Proof Δ (.eq (inputAt k driver g .zero) (askDraw (Permanent.roof .zero))) :=
    SourceBudget.firstCommand rest _ _
  have out := Command.draw (.conjLeft (Launch.begin _ _ _ _)) cmd (Frame.paid pos) plan
  have eq := Proof.conjLeft (.conjRight (.conjRight (.conjRight out)))
  exact (mapTwo Lists.lookup eq (.refl _)).eqTrans (Travel.Birth.old _ (pageSeed k driver _ p))

def fromStart (M i : Term n) (hx : Proof Δ (inBoard k b x))
    (h : Proof Δ (link k p b L u v a t r q)) :
    Proof Δ (atStage k M p b x L i u v a t r q) := by
  have eq := readBack (firstOutput M p hx)
  exact retain hx (fitOfGap (zeroAdd i)) (transport (leftField eq) (rightField eq)
    (first L) (.refl _) (keep M x .zero .zero h))

def bankAfter (M i : Term n) (old : Facts Δ k N b) (al : Proof Δ (aligned L p))
    (page : Proof Δ (Travel.slot p two (before k N))) :
    Proof Δ (atStage k M p b (.numeral k) L i (.numeral (k+1)) (.numeral (k+2))
      (iDot k N) two bank (before k N)) :=
  fromStart M i old.hx (.conjIntro old.hw (.conjIntro old.hi (.conjIntro old.last
    (.conjIntro old.insert (.conjIntro (.conjRight al) page)))))

def composeAtPut (eq : Proof Δ (.eq B (put k M p b c x)))
    (hu : Proof Δ (inBoard k B u)) (hv : Proof Δ (inBoard k B v))
    (hy : Proof Δ (inBoard k B y)) (l : Proof Δ (mem (down B) (pair u v)))
    (r : Proof Δ (mem (down B) (pair v y))) :
    Proof Δ (mem (down B) (pair u y)) := by
  let i := level k b x
  let e := Term.binary (Machine.insertEdges k) b x
  have w := (mapOne (Machine.width k) eq).eqTrans
    ((widthAfter _ _ _ _ _ _ _ _).eqTrans (newWidth k M p b c i .zero e).symmEq)
  have graph := (mapOne .rightCode (mapOne .leftCode (mapOne .rightCode eq))).eqTrans
    ((downAfter k M p b c i .zero e).eqTrans (mapOne .rightCode (closeEq _ _ _ _)))
  exact changeMem graph (Merge.chain _ (replaceBound w (.refl _) hu) (replaceBound w (.refl _) hv)
    (replaceBound w (.refl _) hy) (changeMem graph.symmEq l) (changeMem graph.symmEq r))

def boardChange (k : Nat) (M p b x : Term n) (eq : Proof Δ (.eq j i)) :
    Proof Δ (.eq (boardAt k M p b x j) (boardAt k M p b x i)) :=
  mapOne .rightCode (mapOne .rightCode (mapOne .pred (mapTwo (Machine.batchFold k)
    (mapThree Zero.PR.insCode (mapOne .succ eq) (.refl _) (.refl _)) (.refl _))))

def composeAt (hx : Proof Δ (inBoard k b x))
    (hu : Proof Δ (inBoard k (boardAt k M p b x i) u))
    (hv : Proof Δ (inBoard k (boardAt k M p b x i) v))
    (hy : Proof Δ (inBoard k (boardAt k M p b x i) y))
    (l : Proof Δ (mem (down (boardAt k M p b x i)) (pair u v)))
    (r : Proof Δ (mem (down (boardAt k M p b x i)) (pair v y))) :
    Proof Δ (mem (down (boardAt k M p b x i)) (pair u y)) := by
  let A := Formula.eq i .zero
  let D := Formula.eq i (.unary .succ (.unary .pred i))
  refine casesOf (P := A) (Q := D) (zeroCases i) ?_ ?_
  · have eq := (boardChange k M p b x (assumeEq : Proof (A :: Δ) A)).eqTrans
      (rightField (readBack (firstOutput M p (PRA.under A hx))))
    exact composeAtPut eq (PRA.under A hu) (PRA.under A hv) (PRA.under A hy)
      (PRA.under A l) (PRA.under A r)
  · have eq := (boardChange k M p b x (assumeEq : Proof (D :: Δ) D)).eqTrans
      (rightField (readBack (nextOutput (success M p (.unary .pred i) (PRA.under D hx)))))
    exact composeAtPut eq (PRA.under D hu) (PRA.under D hv) (PRA.under D hy)
      (PRA.under D l) (PRA.under D r)

def toBank (M i : Term n) (old : Facts Δ k N b) (al : Proof Δ (aligned L p))
    (page : Proof Δ (Travel.slot p two (before k N))) :
    Proof Δ (mem (down (boardAt k M p b (.numeral k) i)) (pair (point k b i) (.numeral (k+2)))) := by
  have last := bankAfter M i old al page
  have roof := bankBelow M p i old
  exact composeAt old.hx (active (success M p i old.hx)) (.conjLeft last)
    (.conjLeft (.conjRight last)) (.conjRight (.conjRight roof)) (.conjLeft (.conjRight (.conjRight last)))

end Prefix
end Numerals
end BankSeed
end Launch
end Command
end Generate
end History
end Reserve
end Merge
end TimeTravelZF.Inaccessible.Deduction.Permanent
