import TimeTravelZF.BoundaryRowInsert
import TimeTravelZF.BoundarySequence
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
open Zero.PR
variable {M D₀ : Term n}

/-- Index i requests i+1 births, with the first one based at x. -/
def batchCode (k : Nat) (b x i : Term n) :=
  Term.ternary insCode (.unary .succ i) x (width k b)

def point (k : Nat) (b i : Term n) := Term.binary .add (width k b) i

def consCode (k : Nat) (b x i y : Term n)
    (e : Proof Δ (.eq (.ternary baseCode i x (width k b)) y)) :
    Proof Δ (.eq (batchCode k b x i)
      (cell (Permanent.insert y) (.ternary insCode i x (width k b)))) := by
  let xs := args x (width k b)
  let ys : Fin 4 → Term n := Fin.cases i (Fin.cases (.ternary insCode i x (width k b)) xs)
  have base := (ternaryComp baseCode (.proj 0) (.proj 2) (.proj 3) ys
    (.equation (.proj 0 ys)) (.equation (.proj 2 ys)) (.equation (.proj 3 ys))).eqTrans e
  exact (Proof.equation (.recSucc (.zero 2) Sequence.insStepCode xs i)).eqTrans
    (binaryComp .nodeCode _ (.proj 1) ys (binaryComp .nodeCode _ _ ys (numeralEquation ys 1) base)
      (.equation (.proj 1 ys)))

def firstCode (k : Nat) (b x : Term n) :
    Proof Δ (.eq (batchCode k b x .zero) (cell (Permanent.insert x) .zero)) := by
  have nil := (Proof.equation (Δ := Δ)
    (.recZero (.zero 2) Sequence.insStepCode (args x (width k b)))).eqTrans (.equation (.zero _))
  exact (consCode k b x .zero x (Sequence.firstBase _ _)).eqTrans (mapTwo .nodeCode (.refl _) nil)

def nextCode (k : Nat) (b x i : Term n) :
    Proof Δ (.eq (batchCode k b x (.unary .succ i))
      (cell (Permanent.insert (point k b i)) (batchCode k b x i))) :=
  consCode k b x _ _ (Sequence.laterBase _ _ _)

def output (k : Nat) (M p b x i : Term n) :=
  Permanent.run k M (pair p b) (batchCode k b x i)

def pagesAt (k : Nat) (M p b x i : Term n) := fst (tl (output k M p b x i))
def boardAt (k : Nat) (M p b x i : Term n) := snd (tl (output k M p b x i))

def stage (k : Nat) (M p b x i : Term n) :=
  Formula.conj (.eq (output k M p b x i)
    (packed .one (pair (pagesAt k M p b x i) (boardAt k M p b x i))))
    (.eq (width k (boardAt k M p b x i)) (.unary .succ (point k b i)))

def readBack (eq : Proof Δ (.eq t (packed .one (pair u v)))) :
    Proof Δ (.eq (tl t) (pair u v)) :=
  (mapOne .rightCode (mapOne .pred eq)).eqTrans (Script.Scan.tailEq _ _)

def assemble (eq : Proof Δ (.eq (output k M p b x i) (packed .one (pair u v))))
    (w : Proof Δ (.eq (width k v) (.unary .succ (point k b i)))) :
    Proof Δ (stage k M p b x i) := by
  have e := readBack eq
  exact .conjIntro (eq.eqTrans (mapTwo .nodeCode (.refl _)
    (mapTwo .pairCode (leftField e).symmEq (rightField e).symmEq)))
    ((mapOne (Machine.width k) (rightField e)).eqTrans w)

def fromCode (eq : Proof Δ (.eq (batchCode k b x i) a))
    (ok : Proof Δ (.eq (Permanent.run k M (pair p b) a) t)) :
    Proof Δ (.eq (output k M p b x i) t) :=
  (mapTwo (Lists.fold Machine.beginBatch (Machine.stepBatch (Machine.birthCode k)))
    eq (.refl _)).eqTrans ok

def firstOutput (M p : Term n) (hx : Proof Δ (inBoard k b x)) :
    Proof Δ (.eq (output k M p b x .zero)
      (packed .one (pair (savedPage p b) (put k M p b .zero x)))) :=
  fromCode (firstCode _ _ _) (Permanent.step
    (Target.start (Machine.birthCode k) M (pair p b)) (insertPlan hx))

def active (ok : Proof Δ (stage k M p b x i)) :
    Proof Δ (inBoard k (boardAt k M p b x i) (point k b i)) :=
  replaceBound (.symmEq (.conjRight ok)) (.refl _) (withinSelf _)

def nextOutput (ok : Proof Δ (stage k M p b x i)) :
    let u := pagesAt k M p b x i
    let v := boardAt k M p b x i
    Proof Δ (.eq (output k M p b x (.unary .succ i))
      (packed .one (pair (savedPage u v) (put k M u v .one (point k b i))))) :=
  fromCode (nextCode _ _ _ _) (Permanent.step (.conjLeft ok) (insertPlan (active ok)))

def firstStage (M p : Term n) (hx : Proof Δ (inBoard k b x)) :
    Proof Δ (stage k M p b x .zero) :=
  assemble (firstOutput M p hx)
    ((widthAfter _ _ _ _ _ _ _ _).eqTrans (mapOne .succ (addZero _).symmEq))

def nextStage (ok : Proof Δ (stage k M p b x i)) :
    Proof Δ (stage k M p b x (.unary .succ i)) :=
  assemble (nextOutput ok) ((widthAfter _ _ _ _ _ _ _ _).eqTrans
    (mapOne .succ ((Proof.conjRight ok).eqTrans (addSucc _ _).symmEq)))

end Numerals
end BankSeed
end Launch
end Command
end Generate
end History
end Reserve
end Merge
end TimeTravelZF.Inaccessible.Deduction.Permanent
