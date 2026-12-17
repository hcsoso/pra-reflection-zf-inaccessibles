import TimeTravelZF.BoundaryDebit
set_option autoImplicit false
namespace TimeTravelZF.Inaccessible.Deduction
open Arithmetic Arithmetic.Program PRLogic PRA Stopping
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
variable {n : Nat} {Δ : List (Formula n)}
variable {N h s i p t a b : Term n}

open Script.Scan
namespace Target

def packed (c s : Term n) := Term.binary .nodeCode c s

def unpack (c s : Term n) :
    Proof Δ (.eq (.unary .pred (packed c s)) (pair c s)) :=
  (mapOne .pred (nodeEq _ _)).eqTrans (predSucc _)

def promote (s : Term n) :
    Proof Δ (.eq (.unary Machine.promote (.unary .succ s)) (packed .one s)) := by
  let xs : Fin 1 → Term n := Fin.cases (.unary .succ s) Fin.elim0
  exact takeSucc (.proj 0) _ _ xs (i := s) (.equation (.proj 0 xs))
    (binaryComp .nodeCode _ .pred xs (numeralEquation xs 1) (predSucc _))

def extract (c s : Term n) :
    Proof Δ (.eq (.unary Machine.extract (packed c s)) (.unary .succ s)) := by
  let xs : Fin 1 → Term n := Fin.cases (packed c s) Fin.elim0
  have h := (Proof.equation (Δ := Δ) (.proj 0 xs)).eqTrans (nodeEq c s)
  exact takeSucc (.proj 0) _ _ xs h
    (unaryComp .succ _ xs (right (f := .pred) (xs := xs) (unpack c s)))

def runBatch (make : Program 3) (N p a : Term n) :=
  Term.binary (Lists.fold Machine.beginBatch (Machine.stepBatch make)) a (pair N p)

def start (make : Program 3) (N p : Term n) :
    Proof Δ (.eq (runBatch make N p .zero) (packed .zero p)) := by
  let xs : Fin 1 → Term n := Fin.cases (pair N p) Fin.elim0
  exact (foldNil _ _ _).eqTrans
    (binaryComp .nodeCode _ .rightCode xs (numeralEquation xs 0) (pairFields.right _ _))

def step (make : Program 3) (N p c s i : Term n) :
    Proof Δ (.eq (.ternary (Machine.stepBatch make) i (packed c s) (pair N p))
      (.unary Machine.promote (.ternary make N s (pair c i)))) := by
  let xs : Fin 3 → Term n := Fin.cases i (Fin.cases (packed c s) (Fin.cases (pair N p) Fin.elim0))
  have seed : Proof Δ (.eq (.app Machine.arg xs) (pair N p)) := .equation (.proj 2 xs)
  have prev : Proof Δ (.eq (.app (.proj 1) xs) (packed c s)) := .equation (.proj 1 xs)
  have raw := (unaryComp .pred _ xs prev).eqTrans (unpack c s)
  have payload := binaryComp .pairCode _ (.proj 0) xs (left raw) (.equation (.proj 0 xs))
  exact takeSucc (.proj 1) _ _ xs (prev.eqTrans (nodeEq _ _))
    (unaryComp Machine.promote _ xs (ternaryComp make _ _ _ xs (left seed) (right raw) payload))

variable {make : Program 3} {c u : Term n}

def extend (prev : Proof Δ (.eq (runBatch make N p a) (packed c s)))
    (birth : Proof Δ (.eq (.ternary make N s (pair c i)) (.unary .succ u))) :
    Proof Δ (.eq (runBatch make N p (.binary .nodeCode i a)) (packed .one u)) :=
  (foldCons _ _ _ _ _).eqTrans ((mapThree _ (.refl _) prev (.refl _)).eqTrans
    ((step make N p c s i).eqTrans ((mapOne Machine.promote birth).eqTrans (promote _))))

def finish (prev : Proof Δ (.eq (runBatch make N p a) (packed c s))) :
    Proof Δ (.eq (.unary Machine.extract (runBatch make N p a)) (.unary .succ s)) :=
  (mapOne Machine.extract prev).eqTrans (extract c s)

def birth (N s c i : Term n) := Term.ternary (Machine.birthCode 0) N s (pair c i)

def initialPair (N s t : Term n)
    (first : Proof Δ (.eq (birth (.unary .succ N) (blank N) .zero .one) (.unary .succ s)))
    (second : Proof Δ (.eq (birth (.unary .succ N) s .one .one) (.unary .succ t))) :
    Proof Δ (.eq (boards.beginAt N) (.unary .succ t)) := by
  have base := start (Δ := Δ) (Machine.birthCode 0) (.unary .succ N) (blank N)
  have h := extend (i := .one) base first
  exact (seedCharge N).eqTrans (finish (extend (i := .one) h second))

end Target

end TimeTravelZF.Inaccessible.Deduction
