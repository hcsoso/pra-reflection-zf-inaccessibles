import TimeTravelZF.BoundaryTITupleSentence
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

def program (A : Signed.Formula) (xs : List (Term n)) (g r : Term n) :=
  Test.term (script A xs g r)

def compiled (A : Signed.Formula) (xs : List (Term n)) (g r : Term n) :=
  Term.app (program A xs g r) Term.var

def compileEq (A : Signed.Formula) (xs : List (Term n)) (g r : Term n) :
    Proof Δ (.eq (compiled A xs g r) (script A xs g r)) := by
  have e := Test.termEq (Δ := Δ) Term.var (script A xs g r)
  rw [Term.subst_var] at e
  exact e

def execute (q : Program 3) (A : Signed.Formula) (xs : List (Term n)) (ok : A.arity ≤ xs.length)
    (pos : Proof Δ (present g (rendered (target A xs))))
    (child : Proof Δ (Transfer.checked (scanner q) (depth xs.reverse .one) r (result A xs g))) :
    Proof Δ (Transfer.checked (scanner q) .zero (compiled A xs g r) g) :=
  Reader.change (compileEq A xs g r).symmEq (.refl _) (sentence q A xs ok pos child)

def runLaw (q : Program 3) (A : Signed.Formula) (xs : List (Term n)) (g r : Term n) :=
  Formula.imp (present g (rendered (target A xs)))
    (.imp (Transfer.checked (scanner q) (depth xs.reverse .one) r (result A xs g))
      (Transfer.checked (scanner q) .zero (compiled A xs g r) g))

def runInPRA (q : Program 3) (A : Signed.Formula) (m : Nat) (ok : A.arity ≤ m) :
    Proof (n := 0) [] (Formula.close (m+3) (runLaw q A
      ((Reflection.variables m).map (fun t => rise (rise t))) (.var 1) (.var 0))) := by
  refine Proof.close (.impIntro (.impIntro (execute q A _ ?_
    (.logical (.premise (.succ .zero))) (.logical (.premise .zero)))))
  simpa only [List.length_map,Reflection.variables,List.length_ofFn] using ok

structure Matrix (Δ : List (Formula n)) (A : Signed.Formula) (xs : List (Term n)) (g z : Term n) where
  room : Proof Δ (Internal.lower (depth xs.reverse .one) (.numeral (xs.length+1)))
  matrixHit : Proof Δ (present (result A xs g) (matrix A xs.length))
  least : Proof Δ (present (result A xs g) (val (form (leastInductive xs.length))))
  argument : ∀ j : Nat, ∀ t : Term n, xs[j]? = some t → Proof Δ (present (result A xs g) (rep t j))
  denial : Proof Δ (present (result A xs g) z)

def supply (A : Signed.Formula) (xs : List (Term n))
    (h : Proof Δ (present g z)) (stable : Proof Δ (.eq (.unary Commute.targetLift z) z)) :
    Matrix Δ A xs g z := by
  let e := inputs A xs h stable
  exact ⟨e.room,translated A xs e.matrix,e.least,e.argument,e.denial⟩

def reduce (q : Program 3) (A : Signed.Formula) (xs : List (Term n)) (ok : A.arity ≤ xs.length)
    (pos : Proof Δ (present g (rendered (target A xs))))
    (h : Proof Δ (present g z)) (stable : Proof Δ (.eq (.unary Commute.targetLift z) z))
    (child : Matrix Δ A xs g z →
      Proof Δ (Transfer.checked (scanner q) (depth xs.reverse .one) r (result A xs g))) :
    Proof Δ (Transfer.checked (scanner q) .zero (compiled A xs g r) g) :=
  execute q A xs ok pos (child (supply A xs h stable))

end TimeTravelZF.Inaccessible.Induction.Transfer.Tuple
