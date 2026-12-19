import TimeTravelZF.BoundaryTIGroupFacts
set_option autoImplicit false
namespace TimeTravelZF.Inaccessible.Induction.Transfer.Assemble
open Arithmetic Arithmetic.Program PRLogic PRA
open Aux Aux.Replay.Numeric Aux.Replay.Numeric.Internal Script.Scan TreeScan Lowering
open TreeScan.Library TreeScan.Library.Partial
variable {n : Nat} {Δ : List (Formula n)}
open Inaccessible.Deduction.Permanent.Merge.Reserve.History (numberSubst)
open TreeScan.Travel.Inputs
open Source.Quote (form)
open Library.Encode (val)
open TreeScan.Travel.Agreement
open Literal (rep)
open Script.Counter (block bindRev packedRev matrixCode omegaCode targetEq)
open ZF.Bisimulation
open Arithmetic.Stopping
open Aux.Rows (leastInductive represents)
open Reader (scanner basePath)
variable {a b c z : Term n} {xs : List (Term n)}
variable {q : Program 3} {i d g r : Term n}
open ObjectWalk.DiagonalRead (accepts)
open ObjectWalk
variable {m k : Nat}

variable {A : Signed.Formula}

def Facts.finish (q : Program 3) {g : Term n} (h : Facts Δ A xs z d g)
    (k : Nat) (bound : k ≤ xs.length)
    (no : Proof Δ (present g (tagTerm 8 (all xs (core A xs.length z) k)))) :
    Proof Δ (Transfer.checked (scanner q) d (close A xs z k g) g) := by
  match k with
  | 0 =>
    refine link q h.omega no h.pairFit ?_
    exact Literal.terminalCheck (Reader.splitPath q) d (presentTail _ h.matrix)
      (presentTail _ h.denial) (presentHead _ _)
  | k+1 =>
    have le := Nat.le_trans (Nat.le_succ k) bound
    refine link q (h.inputs k bound) no (h.fit k le) ?_
    exact finish q (h.more _) k le (presentHead _ _)
termination_by structural k

def contradiction (q : Program 3) (h : Facts Δ A xs z d g)
    (no : Proof Δ (present g (tagTerm 8 (goal A xs z)))) :
    Proof Δ (Transfer.checked (scanner q) d (close A xs z xs.length g) g) :=
  h.finish q xs.length (Nat.le_refl _) no

def tree (A : Signed.Formula) (xs : List (Term n)) (z g : Term n) :=
  close A xs z xs.length (deniedCtx (goal A xs z) g)

def discharge (q : Program 3) (h : Facts Δ A xs z d g) :
    Proof Δ (Transfer.checked (scanner q) d (tree A xs z g) (deniedCtx (goal A xs z) g)) :=
  contradiction q (h.more _) (presentHead _ _)

def branch (A : Signed.Formula) (xs : List (Term n)) (z g r : Term n) :=
  cutCell (goal A xs z) g r (tree A xs z g)

def join (q : Program 3) (h : Facts Δ A xs z d g)
    (refute : Proof Δ (Transfer.checked (scanner q) d r (push (goal A xs z) g))) :
    Proof Δ (Transfer.checked (scanner q) d (branch A xs z g r) g) := by
  have rhs := discharge q h
  exact .conjIntro (TreeScan.cut (Reader.rules q).cut (.conjLeft refute) (.conjLeft rhs))
    (WidthScan.cut (h.fit xs.length (Nat.le_refl _)) (.conjRight refute) (.conjRight rhs))

def reduce (q : Program 3) (ok : A.arity ≤ xs.length)
    (pos : Proof Δ (present g (rendered (Tuple.target A xs))))
    (bad : Proof Δ (present g z)) (stable : Proof Δ (.eq (.unary Commute.targetLift z) z))
    (fit : Proof Δ (accepts (Tuple.depth xs.reverse .one) z))
    (refute : Proof Δ (Transfer.checked (scanner q) (Tuple.depth xs.reverse .one) r
      (push (goal A xs z) (Tuple.result A xs g)))) :
    Proof Δ (Transfer.checked (scanner q) .zero
      (Tuple.compiled A xs g (branch A xs z (Tuple.result A xs g) r)) g) :=
  Tuple.reduce q A xs ok pos bad stable (fun data => join q (Facts.ofMatrix data ok fit) refute)

end TimeTravelZF.Inaccessible.Induction.Transfer.Assemble
