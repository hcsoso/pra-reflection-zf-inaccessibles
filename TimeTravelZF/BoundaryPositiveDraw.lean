import TimeTravelZF.BoundaryPositiveBirth
set_option autoImplicit false
namespace TimeTravelZF.Inaccessible.Deduction.Permanent
open Arithmetic Arithmetic.Program PRLogic PRA Stopping
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal Script.Scan TreeScan
open TreeScan.Travel TreeScan.Travel.Grid
variable {n k : Nat} {Δ : List (Formula n)} {b i j x y d a g c : Term n}

variable {N p u v s t r m : Term n}
open Target (packed savedPage runBatch)
open Source (cell)


def table (k : Nat) (N : Term n) := pair
  (.unary (Machine.edges (Machine.table k).same) N)
  (.unary (Machine.edges (Machine.table k).down) N)

def init (k : Nat) (N : Term n) :
    Proof Δ (.eq (.unary (Machine.init k) N) (Target.board .zero .zero (table k N) .zero N .zero)) := by
  let xs : Fin 1 → Term n := Fin.cases N Fin.elim0
  have z := numeralEquation (Δ := Δ) xs 0
  have g := binaryComp (Δ := Δ) .pairCode (Machine.edges (Machine.table k).same)
    (Machine.edges (Machine.table k).down) xs (.refl _) (.refl _)
  have ctl := binaryComp .pairCode (.proj 0) _ xs (.equation (.proj 0 xs)) z
  exact binaryComp .pairCode _ _ xs z (binaryComp .pairCode _ _ xs z
    (binaryComp .pairCode _ _ xs g (binaryComp .pairCode _ _ xs z ctl)))

def run (k : Nat) (N s a : Term n) := runBatch (Machine.birthCode k) N s a
def step (prev : Proof Δ (.eq (run k N s a) (packed c (pair p b))))
    (ok : Proof Δ (.eq (.binary (Machine.plan k) b i) (.unary .succ u))) :
    Proof Δ (.eq (run k N s (cell i a))
      (packed .one (pair (savedPage p b) (afterBirth k N p b c u)))) :=
  Target.extend prev (commit N p c ok)

def paid (k : Nat) (N p d g m c j a : Term n) :=
  Term.ternary (Machine.drawCode k) N (Target.board p d g m (.unary .succ c) j) a

def finish (ok : Proof Δ (.eq (run k N (Target.board p d g m c j) (cell i a)) (packed .one s))) :
    Proof Δ (.eq (paid k N p d g m c j (cell i a)) (.unary .succ s)) :=
  (Target.charge (Machine.batchFold k) N p d g m c j (cell i a) (nodeLive i a)).eqTrans
    (Target.finish ok)

def opening (k : Nat) (N : Term n) := Target.body .zero (table k (.unary .succ N)) .zero (pair N .zero)

def first (k : Nat) (N i : Term n) :=
  afterBirth k (.unary .succ N) .zero (opening k N) .zero (roofLabel k (opening k N) i)

def second (k : Nat) (N i : Term n) :=
  afterBirth k (.unary .succ N) (savedPage .zero (opening k N)) (first k N i) .one
    (roofLabel k (first k N i) i)

def pages (k : Nat) (N i : Term n) :=
  savedPage (savedPage .zero (opening k N)) (first k N i)

def batch (i : Term n) := cell (roof i) (cell (roof i) .zero)

def beginAt (k : Nat) (N i : Term n) :=
  let M := Term.unary .succ N
  Term.ternary (Machine.drawCode k) M (.unary (Machine.init k) M) (batch i)

/-- A single charge buys both births. The first page sees the debited
counter and only the second birth gets the continuation flag. -/
def openPair (N : Term n) (hi : Proof Δ (Internal.lower (.numeral k) i)) :
    Proof Δ (.eq (beginAt k N i) (.unary .succ (pair (pages k N i) (second k N i)))) := by
  let M := Term.unary .succ N
  have h := Target.start (Δ := Δ) (Machine.birthCode k) M (pair .zero (opening k N))
  have f := step (k := k) h (roofPlan _ hi)
  have s := step f (roofPlan _ hi)
  exact (mapThree (Machine.drawCode k) (.refl M) (init k M) (.refl _)).eqTrans
    (finish (p := .zero) (d := .zero) (g := table k M) (m := .zero) (c := N) (j := .zero) s)

def openLive (k : Nat) (N : Term n) :
    Proof Δ (nonzeroTerm (beginAt k N .zero)) :=
  liveEq (openPair N (k := k) (fitOfGap (zeroAdd _))).symmEq (.succNotZero _)

end TimeTravelZF.Inaccessible.Deduction.Permanent
