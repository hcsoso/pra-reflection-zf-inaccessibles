import TimeTravelZF.CounterProductWitness
set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

namespace Script.Counter
open Script.Scan TreeScan
variable {n : Nat} {Δ : List (Formula n)} {p a l t x y s d : Term n}

namespace Evaluation
open TreeScan.Travel.Inputs
open TreeScan.Travel.Agreement.ProofTree.Depth.Ledger.Seal.Back.Uniform
variable {g b q w : Term n} {xs : List (Term n)} {P Q : Formula n}

open Template
variable {ρ : Rename.Slots n} {Γ Ω : List Pattern} {A : Pattern}

namespace Graph
open Extension
namespace Binary
open Graph.Trace
open Numerals (moveContext moveScript)
open Conflict (subSlots subPattern subScript subCost litSlots)
variable {mul up : Bool} {m : Nat} {i j h : Term n}

namespace ProductRun
open Code (labels subLabels)

def initial : (up : Bool) → Derives 0 [baseCase true up]
  | false => initialDown true
  | true => initialMul

def first (up : Bool) (x : Term n) := (initial up).compile (labels true x .zero) Term.numeral

def baseRun (up : Bool) (b : Term n) (sc : Proof Δ (inScope d g))
    (h : Proof Δ (present g (Code.claim true up x .zero))) :
    Proof Δ (segment (first up x).program d g b (first up x).cost) :=
  (first up x).run b (fun j e => False.elim (Nat.not_lt_zero j e)) sc
    (.cons (memTransport (.refl _) (Code.zero true up x).symmEq h) .nil)

def down (x i : Term n) := mulDown.compile (labels true x i) Term.numeral
def forward (x i : Term n) := mulUp.compile (labels true x i) Term.numeral

def inner (up : Bool) (x i : Term n) :=
  if up then Counter.join (ProductWitness.target (.binary .mul x i))
    (forward x i).program (ProductWitness.program (.binary .mul x i))
  else (down x i).program

def innerCost (up : Bool) (x i : Term n) :=
  if up then Term.unary .succ (.binary .add (forward x i).cost
    (ProductWitness.cost (.binary .mul x i)))
  else (down x i).cost

def innerRun (up : Bool) (x i b : Term n) (sc : Proof Δ (inScope d g))
    (old : Proof Δ (present g (negCode (Code.claim true up x i))))
    (extra : Proof Δ (present g (negCode (Code.claim false up (.binary .mul x i) x))))
    (h : Proof Δ (present g (Code.claim true up x (.unary .succ i)))) :
    Proof Δ (segment (inner up x i) d g b (innerCost up x i)) := by
  have next := memTransport (.refl _) (Code.mulStep up x i).symmEq h
  rw [← Code.extraCode] at extra
  rw [← Code.raw] at old
  cases up
  · exact (down x i).run b (fun j e => False.elim (Nat.not_lt_zero j e)) sc
      (.cons old (.cons extra (.cons next .nil)))
  · have fit : Proof Δ (fitsAt d (ProductWitness.target (.binary .mul x i))) :=
      Pattern.scope _ ProductWitness.witnessFor (m := 0) (by decide)
        (fun j e => False.elim (Nat.not_lt_zero j e))
    exact cut fit ((forward x i).run _ (fun j e => False.elim (Nat.not_lt_zero j e))
      (scopeCons fit sc) (.cons (presentTail _ old) (.cons (presentTail _ extra)
        (.cons (presentHead _ _) (.cons (presentTail _ next) .nil)))))
      (ProductWitness.run _ b (scopeCons (negateFit fit) sc) (presentHead _ _))

def branch (up : Bool) (x i : Term n) :=
  Counter.join (Code.claim false up (.binary .mul x i) x)
    ((SumRun.scheme up).script (.binary .mul x i) x) (inner up x i)

def branchCost (up : Bool) (x i : Term n) :=
  Term.unary .succ (.binary .add ((SumRun.scheme up).total (.binary .mul x i) x) (innerCost up x i))

def grow (up : Bool) (x i q : Term n) :=
  Counter.join (negCode (Code.claim true up x i)) (branch up x i)
    (forceCode (Code.claim true up x i) q)

def longer (up : Bool) (x i t : Term n) := Term.unary .succ
  (.binary .add (branchCost up x i) (.unary .succ t))

def growRun (up : Bool) (sc : Proof Δ (inScope d g))
    (h : Proof Δ (present g (Code.claim true up x (.unary .succ i))))
    (sub : Proof Δ (segment q d (Code.deeper true up x i g) b t)) :
    Proof Δ (segment (grow up x i q) d g b (longer up x i t)) := by
  have a := negateFit (Code.fits (Δ := Δ) true up x i d)
  have c := Code.fits (Δ := Δ) false up (.binary .mul x i) x d
  have more := scopeCons a sc
  exact cut a (cut c (SumRun.refute up _ (scopeCons c more) (presentHead _ _))
    (innerRun up x i _ (scopeCons (negateFit c) more)
      (presentTail _ (presentHead _ _)) (presentHead _ _) (presentTail _ (presentTail _ h))))
    (double (scopeCons (negateFit a) sc) (presentHead _ _) sub)

end ProductRun
end Binary
end Graph

end Evaluation

end Script.Counter
end TimeTravelZF.Aux.Replay.Numeric.Internal
