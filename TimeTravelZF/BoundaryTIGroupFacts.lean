import TimeTravelZF.BoundaryTIMatrixBook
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

def withTail (a b g r : Term n) :=
  cutCell b g (TreeScan.terminal a b (push b g)) r

def link (q : Program 3) (yes : Proof Δ (present g a))
    (no : Proof Δ (present g (tagTerm 8 (joinCode 9 a b))))
    (fit : Proof Δ (accepts d b))
    (sub : Proof Δ (Transfer.checked (scanner q) d r (deniedCtx b g))) :
    Proof Δ (Transfer.checked (scanner q) d (withTail a b g r) g) := by
  have l := Literal.terminalCheck (Reader.splitPath q) d (presentTail b yes)
    (presentHead b g) (presentTail b no)
  exact .conjIntro (TreeScan.cut (Reader.rules q).cut (.conjLeft l) (.conjLeft sub))
    (WidthScan.cut fit (.conjRight l) (.conjRight sub))

def arg (xs : List (Term n)) (k : Nat) := rep (xs[k]?.getD .zero) k

def all (xs : List (Term n)) (z : Term n) : Nat → Term n
  | 0 => z
  | k+1 => joinCode 9 (arg xs k) (all xs z k)

def least (k : Nat) := val (n := n) (form (leastInductive k))
def pair (A : Signed.Formula) (k : Nat) (z : Term n) := joinCode 9 (Tuple.matrix A k) z
def core (A : Signed.Formula) (k : Nat) (z : Term n) := joinCode 9 (least k) (pair A k z)
def goal (A : Signed.Formula) (xs : List (Term n)) (z : Term n) :=
  all xs (core A xs.length z) xs.length

def closeCore (A : Signed.Formula) (k : Nat) (z g : Term n) :=
  withTail (least k) (pair A k z) g
    (TreeScan.terminal (Tuple.matrix A k) z (deniedCtx (pair A k z) g))

def close (A : Signed.Formula) (xs : List (Term n)) (z : Term n) : Nat → Term n → Term n
  | 0, g => closeCore A xs.length z g
  | k+1, g =>
    let b := all xs (core A xs.length z) k
    withTail (arg xs k) b g (close A xs z k (deniedCtx b g))

structure Facts (Δ : List (Formula n)) (A : Signed.Formula) (xs : List (Term n))
    (z d g : Term n) where
  room : Proof Δ (Internal.lower d (.numeral (xs.length+1)))
  arity : A.arity ≤ xs.length
  matrix : Proof Δ (present g (Tuple.matrix A xs.length))
  omega : Proof Δ (present g (least xs.length))
  inputs : ∀ j < xs.length, Proof Δ (present g (arg xs j))
  denial : Proof Δ (present g z)
  fits : Proof Δ (accepts d z)

variable {A : Signed.Formula}

def Facts.more (h : Facts Δ A xs z d g) (a : Term n) : Facts Δ A xs z d (push a g) :=
  ⟨h.room,h.arity,presentTail _ h.matrix,presentTail _ h.omega,
    fun j hj => presentTail _ (h.inputs j hj),presentTail _ h.denial,h.fits⟩

def Facts.ofMatrix (h : Tuple.Matrix Δ A xs g z) (ok : A.arity ≤ xs.length)
    (fit : Proof Δ (accepts (Tuple.depth xs.reverse .one) z)) :
    Facts Δ A xs z (Tuple.depth xs.reverse .one) (Tuple.result A xs g) := by
  refine ⟨h.room,ok,h.matrixHit,h.least,?_,h.denial,fit⟩
  intro j hj
  unfold arg
  rw [List.getElem?_eq_getElem hj]
  exact h.argument j xs[j] (List.getElem?_eq_getElem hj)

def Facts.pairFit (h : Facts Δ A xs z d g) : Proof Δ (accepts d (pair A xs.length z)) :=
  DiagonalRead.join (WidthScan.Compiler.quotedForm _
    (F.embed_fits (templates.preservesScope (ZF.Omega.scoped_translate A h.arity)) 0).1 h.room) h.fits

def Facts.coreFit (h : Facts Δ A xs z d g) : Proof Δ (accepts d (core A xs.length z)) :=
  DiagonalRead.join (WidthScan.Compiler.quotedForm _
    (Rows.fitsLeast (m := 0) (Nat.lt_succ_self xs.length)).1 h.room) h.pairFit

def Facts.fit (h : Facts Δ A xs z d g) (k : Nat) (bound : k ≤ xs.length) :
    Proof Δ (accepts d (all xs (core A xs.length z) k)) := by
  match k with
  | 0 => exact h.coreFit
  | k+1 =>
    let x := xs[k]?.getD .zero
    have e := (Literal.plain (Δ := Δ) x k).eqTrans (Literal.compile _ x).symmEq
    have f := Literal.width x (represents (.var 0) k)
      (Rows.fitRep (i := .var 0) (m := 1) (by decide) (show k < xs.length+1 by omega)).1 h.room
    exact DiagonalRead.join ((mapTwo DiagonalRead.widthTest (.refl d) e).eqTrans f)
      (h.fit k (by omega))
termination_by structural k

end TimeTravelZF.Inaccessible.Induction.Transfer.Assemble
