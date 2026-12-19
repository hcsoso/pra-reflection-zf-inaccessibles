import TimeTravelZF.BoundaryTITupleSlots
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

def target (A : Signed.Formula) (xs : List (Term n)) :=
  Term.binary .conclusionAt (.numeral A.code) (Theory.packed xs)

def body (A : Signed.Formula) (xs : List (Term n)) : Term n := matrixCode xs.length A
def tail (A : Signed.Formula) (xs : List (Term n)) := bindRev (body A xs) xs.reverse

def expose (A : Signed.Formula) (xs : List (Term n)) (ok : A.arity ≤ xs.length) :
    Proof Δ (.eq (rendered (target A xs)) (rendered (block omegaCode (tail A xs)))) := by
  have h := targetEq (Δ := Δ) A xs.reverse (by simpa using ok)
  rw [List.length_reverse] at h
  unfold target Theory.packed
  rw [ZFReduction.Prefix.packOrder]
  exact mapOne (Source.render templates) h

def initial (A : Signed.Formula) (xs : List (Term n)) (g : Term n) :=
  context (rendered omegaCode) (rendered (tail A xs)) g

def result (A : Signed.Formula) (xs : List (Term n)) (g : Term n) :=
  finalCtx (body A xs) xs.reverse (initial A xs g)

def script (A : Signed.Formula) (xs : List (Term n)) (g r : Term n) :=
  openCell (rendered omegaCode) (rendered (tail A xs)) g
    (peel (body A xs) r xs.reverse (initial A xs g))

def inputs (A : Signed.Formula) (xs : List (Term n))
    (h : Proof Δ (present g z)) (stable : Proof Δ (.eq (.unary Commute.targetLift z) z)) :
    Ready Δ (depth xs.reverse .one) (result A xs g) (body A xs) z xs := by
  have e := Ready.finish (body A xs) xs.reverse (Ready.start g (tail A xs) h stable)
  rw [List.reverse_reverse,List.append_nil] at e
  exact e

def sentence (q : Program 3) (A : Signed.Formula) (xs : List (Term n)) (ok : A.arity ≤ xs.length)
    (pos : Proof Δ (present g (rendered (target A xs))))
    (child : Proof Δ (Transfer.checked (scanner q) (depth xs.reverse .one) r (result A xs g))) :
    Proof Δ (Transfer.checked (scanner q) .zero (script A xs g r) g) := by
  refine openBlock q (Literal.member (expose A xs ok) pos) ?_
  exact peelProof q (body A xs) xs.reverse (presentTail _ (presentHead _ _)) child

def matrix (A : Signed.Formula) (m : Nat) :=
  val (n := n) (form (Theory.Compile.interpreted (ZF.Omega.translate m A)))

def translated (A : Signed.Formula) (xs : List (Term n))
    (h : Proof Δ (present g (rendered (body A xs)))) :
    Proof Δ (present g (matrix A xs.length)) :=
  Literal.member (Theory.Compile.quote Encode.args (ZF.Omega.translate xs.length A)).symmEq h

def sentenceLaw (q : Program 3) (A : Signed.Formula) (xs : List (Term n)) (g r : Term n) :=
  Formula.imp (present g (rendered (target A xs)))
    (.imp (Transfer.checked (scanner q) (depth xs.reverse .one) r (result A xs g))
      (Transfer.checked (scanner q) .zero (script A xs g r) g))

def inPRA (q : Program 3) (A : Signed.Formula) (m : Nat) (ok : A.arity ≤ m) :
    Proof (n := 0) [] (Formula.close (m+3) (sentenceLaw q A
      (Reflection.variables m |>.map (fun t => rise (rise t))) (.var 1) (.var 0))) := by
  refine Proof.close (.impIntro (.impIntro (sentence q A _ ?_
    (.logical (.premise (.succ .zero))) (.logical (.premise .zero)))))
  simpa only [List.length_map,Reflection.variables,List.length_ofFn] using ok

end TimeTravelZF.Inaccessible.Induction.Transfer.Tuple
