import TimeTravelZF.BoundaryLocalRoof
set_option autoImplicit false
namespace TimeTravelZF.Inaccessible.Deduction.Permanent
open Arithmetic Arithmetic.Program PRLogic PRA Stopping
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal Script.Scan TreeScan
open TreeScan.Travel TreeScan.Travel.Grid
variable {n k : Nat} {Δ : List (Formula n)} {b i j x y d a g c : Term n}

variable {N p u v s t r m : Term n}
open Target (packed savedPage runBatch)
open Source (cell)

namespace Series
variable {f e : Term n} {h l : Nat}

structure Stage (n : Nat) where
  archive : Term n
  board : Term n

def flag : Nat → Term n
  | 0 => .zero
  | _+1 => .one

def batchAt (i : Term n) : Nat → Term n
  | 0 => .zero
  | h+1 => cell (roof i) (batchAt i h)

def stage (k : Nat) (N p b i : Term n) : Nat → Stage n
  | 0 => ⟨p,b⟩
  | h+1 =>
    let w := stage k N p b i h
    ⟨savedPage w.archive w.board,
      afterBirth k N w.archive w.board (flag h) (roofLabel k w.board i)⟩

def body (k : Nat) (N p b i : Term n) (h : Nat) := (stage k N p b i h).board
def logAt (k : Nat) (N p b i : Term n) (h : Nat) := (stage k N p b i h).archive
def handle (k : Nat) (N p b i : Term n) (h : Nat) := width k (body k N p b i h)
def stateAt (k : Nat) (N p b i : Term n) (h : Nat) :=
  pair (logAt k N p b i h) (body k N p b i h)

def next (k : Nat) (N p b i : Term n) (h : Nat) :
    Proof Δ (.eq (handle k N p b i (h+1)) (.unary .succ (handle k N p b i h))) :=
  widthAfter k N (logAt k N p b i h) (body k N p b i h) (flag h) i .one _

def batchRun (N p b : Term n) (hi : Proof Δ (Internal.lower (.numeral k) i)) (h : Nat) :
    Proof Δ (.eq (run k N (pair p b) (batchAt i h)) (packed (flag h) (stateAt k N p b i h))) := by
  induction h with
  | zero => exact Target.start _ _ _
  | succ h ih =>
    exact step (p := logAt k N p b i h) (b := body k N p b i h) ih (roofPlan _ hi)

def tapeAt (k : Nat) (t i : Term n) (h : Nat) := addMove k t .draw (batchAt i h)

def runEq (prev : Proof Δ (.eq (resultAt k N t)
      (.unary .succ (Target.board p d g m (.unary .succ c) r))))
    (hi : Proof Δ (Internal.lower (.numeral k) i)) (h : Nat) :
    Proof Δ (.eq (resultAt k N (tapeAt k t i (h+1)))
      (.unary .succ (stateAt k N p (chargedBody d g m c r) i (h+1)))) :=
  advance .draw prev (finish (i := roof i) (a := batchAt i h)
    (batchRun N p (chargedBody d g m c r) hi (h+1)))

def pageLast (g a : Term n) : Proof Δ (slot (savedPage g a) (.unary Lists.size g) a) :=
  (mapTwo Lists.lookup (extendEq _ _).symmEq (.refl _)).eqTrans (Travel.Birth.last _ _)

def archived (k : Nat) (N p b i : Term n) (lt : l < h) :
    Proof Δ (slot (logAt k N p b i h) (.unary Lists.size (logAt k N p b i l))
      (body k N p b i l)) := by
  induction h with
  | zero => omega
  | succ h ih =>
    by_cases eq : l = h
    · subst l
      exact pageLast (logAt k N p b i h) (body k N p b i h)
    exact Travel.Birth.old (cell (body k N p b i h) .zero) (ih (by omega))

def saved (k : Nat) (N p b i : Term n) (l : Nat) :=
  record N (logAt k N p b i l) (handle k N p b i l) i .one

def dotsNext (k : Nat) (N p b i : Term n) (h : Nat) :
    Proof Δ (.eq (fst (body k N p b i (h+1)))
      (savedPage (fst (body k N p b i h)) (saved k N p b i h))) :=
  (sameDots k N (logAt k N p b i h) (body k N p b i h) (flag h) i .one
    (.binary (Machine.upperEdges k) (body k N p b i h) i)).eqTrans (appendEq _ _ _ _ _ _ _ _)

def dotAt (k : Nat) (N p b i : Term n) (lt : l < h) :
    Proof Δ (slot (fst (body k N p b i h)) (.unary Lists.size (fst (body k N p b i l)))
      (saved k N p b i l)) := by
  induction h with
  | zero => omega
  | succ h ih =>
    refine (mapTwo Lists.lookup (dotsNext k N p b i h) (.refl _)).eqTrans ?_
    by_cases eq : l = h
    · subst l
      exact pageLast _ _
    exact Travel.Birth.old _ (ih (by omega))

def ordinaryAt (k : Nat) (N p b i : Term n) (lt : l < h) :
    Proof Δ (.eq (.binary (Machine.ordinary k) (body k N p b i h) (handle k N p b i l))
      (.unary .succ (saved k N p b i l))) := by
  let ys : Fin 2 → Term n := Fin.cases (body k N p b i h) (Fin.cases (handle k N p b i l) Fin.elim0)
  have idx := (Proof.equation (Δ := Δ) (.proj 1 ys)).eqTrans (widthEq k (body k N p b i l))
  have cmp := (binaryComp .sub _ _ ys (numeralEquation ys k) idx).eqTrans (subBound _ _)
  have off := (binaryComp .sub _ _ ys idx (numeralEquation ys k)).eqTrans (cancelFirst _ _)
  exact takeZero _ _ _ ys cmp ((binaryComp Lists.lookup _ _ ys
    (unaryComp .leftCode (.proj 0) ys (.equation (.proj 0 ys))) off).eqTrans (dotAt k N p b i lt))

end Series
end TimeTravelZF.Inaccessible.Deduction.Permanent
