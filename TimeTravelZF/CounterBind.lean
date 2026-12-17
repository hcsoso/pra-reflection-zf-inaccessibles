import TimeTravelZF.CounterOpen
import TimeTravelZF.ClauseBooks
import TimeTravelZF.TupleProgram
set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

namespace Script.Counter
open Script.Scan TreeScan
variable {n : Nat} {Δ : List (Formula n)} {p a l t x y s d : Term n}

variable {b g q : Term n}

def block (x y : Term n) := existsCode (sourceJoin x y)
def inside (x y g : Term n) :=
  push x (push y (push (sourceJoin x y) (lifted g)))
def openCode (x y q : Term n) :=
  push (.numeral 7) (.binary .pairCode (sourceJoin x y)
    (push (.numeral 5) (args x y q)))

def insideScope (scope : Proof Δ (inScope d g)) (mem : Proof Δ (present g (block x y))) :
    Proof Δ (inScope (.unary .succ d) (inside x y g)) := by
  have body := existsScope (memberScope scope mem)
  have parts := joinScope body
  exact scopeCons (.conjLeft parts) (scopeCons (.conjRight parts)
    (scopeCons body (liftScope scope)))

/-- Opening the set of integers and opening each of the specified
numerals use the same two script instructions. -/
def openBlock (scope : Proof Δ (inScope d g)) (mem : Proof Δ (present g (block x y)))
    (sub : Proof Δ (segment q (.unary .succ d) (inside x y g) b t)) :
    Proof Δ (segment (openCode x y q) d g b (.unary .succ (.unary .succ t))) := by
  have body := existsScope (memberScope scope mem)
  exact witness scope mem (unpack (scopeCons body (liftScope scope)) (presentHead _ _) sub)

def tupleStep : Program 3 :=
  let c : Program 3 := .proj 0
  let last := tailP.apply₁ c
  let tail := headP.apply₁ c
  let body := readTable.apply₃ c (.proj 1) tail
  ifZero.apply₃ c (.proj 2) (Schema.exP (Schema.conjP (numeralZF.apply₁ last) body))

def specializeAt (s a : Term n) := Term.binary (paramCourse tupleStep) s a

def nilTuple (a : Term n) : Proof Δ (.eq (specializeAt .zero a) a) := by
  let xs := input .zero (.binary (paramTable tupleStep) .zero a) a
  refine (courseEquation tupleStep .zero a).eqTrans ?_
  unfold tupleStep
  exact takeZero (.proj 0) (.proj 2) _ xs (.equation (.proj 0 xs)) (.equation (.proj 2 xs))

def snocTuple (x s a : Term n) :
    Proof Δ (.eq (specializeAt (push x s) a)
      (block (.unary numeralZF x) (specializeAt s a))) := by
  let c := push x s
  let xs := input c (.binary (paramTable tupleStep) c a) a
  have h : Proof Δ (.eq (.app (.proj 0) xs) c) := .equation (.proj 0 xs)
  have last := (unaryComp tailP _ xs h).eqTrans (pairFields.tailNode x s)
  have tail := (unaryComp headP _ xs h).eqTrans (pairFields.headNode x s)
  have body := (ternaryComp .readTable _ (.proj 1) _ xs h (.equation (.proj 1 xs)) tail).eqTrans
    (readTail tupleStep x s a)
  refine (courseEquation tupleStep c a).eqTrans ?_
  unfold tupleStep
  exact takeSucc (.proj 0) (.proj 2) _ xs (h.eqTrans (nodeEq _ _))
    (fixedEq 4 (fixedEq 3 (binaryComp .pairCode _ _ xs (unaryComp numeralZF _ xs last) body)))

def omegaCode : Term n := Rename.shapeTerm 0 Term.numeral (ZF.Omega.leastInductive 0)

def wrapEq (s a : Term n) : Proof Δ (.eq (.binary wrapTuple s a)
    (block omegaCode (specializeAt s a))) := by
  let xs : Fin 2 → Term n := Fin.cases s (Fin.cases a Fin.elim0)
  exact fixedEq 4 (fixedEq 3 (binaryComp .pairCode _ (paramCourse tupleStep) xs
    (Clauses.fixedSyntax xs (ZF.Omega.leastInductive 0)) (.refl _)))

/-- The head of this list is the last parameter supplied. -/
def packedRev : List (Term n) → Term n
  | [] => .zero
  | x :: xs => push x (packedRev xs)

def bindRev (a : Term n) : List (Term n) → Term n
  | [] => a
  | x :: xs => block (.unary numeralZF x) (bindRev a xs)

def bindEq (a : Term n) : (xs : List (Term n)) →
    Proof Δ (.eq (specializeAt (packedRev xs) a) (bindRev a xs))
  | [] => nilTuple a
  | x :: xs =>
    (snocTuple x _ a).eqTrans (mapTwo .nodeCode (.refl _)
      (mapTwo .nodeCode (.refl _) (mapTwo .pairCode (.refl _) (bindEq a xs))))

def wrapped (a : Term n) (xs : List (Term n)) :
    Proof Δ (.eq (.binary wrapTuple (packedRev xs) a) (block omegaCode (bindRev a xs))) :=
  (wrapEq _ _).eqTrans (mapTwo .nodeCode (.refl _)
    (mapTwo .nodeCode (.refl _) (mapTwo .pairCode (.refl _) (bindEq a xs))))

end Script.Counter
end TimeTravelZF.Aux.Replay.Numeric.Internal
