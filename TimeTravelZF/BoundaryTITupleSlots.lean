import TimeTravelZF.BoundaryTITupleOpen
set_option autoImplicit false
namespace TimeTravelZF.Inaccessible.Induction.Transfer.Tuple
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

structure Ready (Δ : List (Formula n)) (d g b z : Term n) (xs : List (Term n)) where
  room : Proof Δ (Internal.lower d (.numeral (xs.length+1)))
  matrix : Proof Δ (present g (rendered b))
  least : Proof Δ (present g (val (form (leastInductive xs.length))))
  argument : ∀ j : Nat, ∀ t : Term n, xs[j]? = some t → Proof Δ (present g (rep t j))
  denial : Proof Δ (present g z)
  stable : Proof Δ (.eq (.unary Commute.targetLift z) z)

def Ready.next (old : Ready Δ d g (block (actual i) b) z xs) :
    Ready Δ (.unary .succ d) (extendCtx i b g) b z (i :: xs) where
  room := incBound old.room
  matrix := presentTail _ (presentTail _ (presentHead _ _))
  least := inheritAt i b (liftLeast _) old.least
  argument j t eq := by
    cases j with
    | zero =>
      have same : i = t := Option.some.inj eq
      subst t
      exact presentHead _ _
    | succ j =>
      exact inheritAt i b (liftRep t j) (old.argument j t eq)
  denial := inheritAt i b old.stable old.denial
  stable := old.stable

def Ready.start (g b : Term n) (h : Proof Δ (present g z))
    (e : Proof Δ (.eq (.unary Commute.targetLift z) z)) :
    Ready Δ .one (context (rendered omegaCode) (rendered b) g) b z [] where
  room := withinSelf _
  matrix := presentTail _ (presentHead _ _)
  least := Literal.member
    (Theory.Compile.quote Encode.args (ZF.Omega.leastInductive 0)).symmEq (presentHead _ _)
  argument j t eq := by simp at eq
  denial := presentTail _ (presentTail _ (presentTail _ (Literal.member e (mapMember _ h))))
  stable := e

def finalCtx (a : Term n) : List (Term n) → Term n → Term n
  | [], g => g
  | i :: is, g => finalCtx a is (extendCtx i (bindRev a is) g)

def depth : List (Term n) → Term n → Term n
  | [], d => d
  | _ :: is, d => depth is (.unary .succ d)

def peel (a : Term n) (r : Term n) : List (Term n) → Term n → Term n
  | [], _ => r
  | i :: is, g => bind i (bindRev a is) g (peel a r is (extendCtx i (bindRev a is) g))

def Ready.finish (a : Term n) (is : List (Term n)) {d g : Term n} {xs : List (Term n)}
    (old : Ready Δ d g (bindRev a is) z xs) :
    Ready Δ (depth is d) (finalCtx a is g) a z (is.reverse ++ xs) := by
  match is with
  | [] => exact old
  | i :: is =>
    rw [List.reverse_cons,List.append_assoc,List.singleton_append]
    exact finish a is (old.next (i := i) (b := bindRev a is))
termination_by structural is

def peelProof (q : Program 3) (a : Term n) (is : List (Term n)) {d g : Term n}
    (pos : Proof Δ (present g (rendered (bindRev a is))))
    (child : Proof Δ (Transfer.checked (scanner q) (depth is d) r (finalCtx a is g))) :
    Proof Δ (Transfer.checked (scanner q) d (peel a r is g) g) := by
  match is with
  | [] => exact child
  | i :: is =>
    refine single (i := i) (b := bindRev a is) q pos ?_
    exact peelProof q a is (presentTail _ (presentTail _ (presentHead _ _))) child
termination_by structural is

end TimeTravelZF.Inaccessible.Induction.Transfer.Tuple
