import TimeTravelZF.BoundaryTableInsertLaw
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

variable {cfg : Header n} {src dst : Row n}

namespace Insertion

/-- The fold reads the innermost cell first. The insert starts a new
draw. Both subsequent roofs have the continuation bit set. -/
def batch (x a : Term n) := cell (roof a) (cell (roof a) (cell (Permanent.insert x) .zero))
def base (k : Nat) (N p b x : Term n) :=
  afterBirth k N p b .zero (insertLabel k b x)
def firstLog (p b : Term n) := savedPage p b
def secondLog (k : Nat) (N p b x : Term n) := savedPage (firstLog p b) (base k N p b x)
def firstRoof (k : Nat) (N p b x a : Term n) :=
  let v := base k N p b x
  afterBirth k N (firstLog p b) v .one (roofLabel k v a)
def log (k : Nat) (N p b x a : Term n) := savedPage (secondLog k N p b x) (firstRoof k N p b x a)
def board (k : Nat) (N p b x a : Term n) :=
  let v := firstRoof k N p b x a
  afterBirth k N (secondLog k N p b x) v .one (roofLabel k v a)

def runBatchEq (N p : Term n) (pos : Proof Δ (inBoard k b x))
    (hi : Proof Δ (Internal.lower (.numeral k) a)) :
    Proof Δ (.eq (Permanent.run k N (pair p b) (batch x a))
      (packed .one (pair (log k N p b x a) (board k N p b x a)))) := by
  have nil := Target.start (Δ := Δ) (Machine.birthCode k) N (pair p b)
  have one := Permanent.step nil (insertPlan pos)
  have two := Permanent.step one (roofPlan _ hi)
  exact Permanent.step two (roofPlan _ hi)

def legalDraw (prev : Proof Δ (.eq (resultAt k N t)
      (.unary .succ (Target.board p d g m (.unary .succ c) r))))
    (pos : Proof Δ (inBoard k (chargedBody d g m c r) x))
    (hi : Proof Δ (Internal.lower (.numeral k) a)) :
    let b := chargedBody d g m c r
    Proof Δ (.eq (resultAt k N (addMove k t .draw (batch x a)))
      (.unary .succ (pair (log k N p b x a) (board k N p b x a)))) :=
  Permanent.advance .draw prev (Permanent.finish (runBatchEq N p pos hi))

def row (k : Nat) (cfg : Header n) (src : Row n) (d g m c r x a : Term n) : Row n :=
  let b := chargedBody d g m c r
  { src with
    log := log k cfg.budget src.log b x a
    board := board k cfg.budget src.log b x a
    tape := addMove k src.tape .draw (batch x a) }

def drawing (k : Nat) (cfg : Header n) (src dst : Row n) (d g m c r x a : Term n) :=
  Formula.conj (.eq src.board (chargedBody d g m (.unary .succ c) r))
    (.conj (inBoard k (chargedBody d g m c r) x)
    (.conj (Internal.lower (.numeral k) a)
      (matchesRow dst (row k cfg src d g m c r x a))))

def step (old : Proof Δ (ready k cfg src))
    (ok : Proof Δ (drawing k cfg src dst d g m c r x a)) :
    Proof Δ (ready k cfg dst) := by
  have pre := setBoard old (.conjLeft ok)
  have out := legalDraw (.conjLeft pre) (.conjLeft (.conjRight ok)) (.conjLeft (.conjRight (.conjRight ok)))
  have data := changeControl (pair c r) (unpack (.conjRight pre))
  have one := birth .zero (level k (chargedBody d g m c r) x) .zero
    (.binary (Machine.insertEdges k) (chargedBody d g m c r) x) data
  exact transfer (.conjRight (.conjRight (.conjRight ok))) (.conjIntro out
    (pack (birth .one a .one _ (birth .one a .one _ one))))
end Insertion
end History
end Reserve
end Merge
end TimeTravelZF.Inaccessible.Deduction.Permanent
