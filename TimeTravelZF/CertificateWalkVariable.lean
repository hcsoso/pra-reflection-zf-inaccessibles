import TimeTravelZF.CertificateWalkTerm

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Walk
open Program PRLogic PRA Scan Scan.MP Assembly
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open TreeScan.Travel.Agreement hiding project
open Indexed (X W fetch scan)
variable {n : Nat} {Δ : List (Formula n)}
variable {x y z d v a b t : Term n} {f g : Program 2}

def var (i : Nat) : Term n := cons .zero (.numeral i)
def raised (d : Nat) (t : Term n) := Term.binary Substitution.raise (.numeral d) t

def raisedZero (t : Term n) : Proof Δ (.eq (raised 0 t) t) := by
  let xs : Fin 1 → Term n := Fin.cases t Fin.elim0
  exact (recBase t (.proj 0) (Shift.expr.apply₂ (.proj 1) (.zero 3))).eqTrans
    (.equation (.proj 0 xs))

def raisedNext (d : Nat) (t : Term n) :
    Proof Δ (.eq (raised (d+1) t) (Action.term .shift .zero (raised d t))) := by
  let xs := Scan.inputs (.numeral d) (raised d t) t
  have u : Proof Δ (.eq (.app (.proj 1) xs) (raised d t)) := .equation (.proj 1 xs)
  exact (recStep (.numeral d) t (.proj 0) (Shift.expr.apply₂ (.proj 1) (.zero 3))).eqTrans
    ((binaryComp Shift.expr _ (.zero 3) xs u (.equation (.zero xs))).eqTrans (Action.shiftTerm _ _))

def shiftVar (i j : Nat) :
    Proof Δ (.eq (Action.term .shift (.numeral j) (var i)) (var (if i < j then i else i+1))) := by
  let xs := frame (n := n) ordinary (var i) (.numeral j)
  have s := source (Δ := Δ) ordinary (var i) (.numeral j)
  have p := MP.right s
  have q := depth (Δ := Δ) ordinary (var i) (.numeral j)
  refine (shiftOpen _ _).eqTrans (takeZero _ Shift.variableP _ xs (MP.left s) ?_)
  refine pairAt (Proof.equation (.zero xs)) ?_
  by_cases lt : i < j
  · rw [ite_eq_left lt]
    exact lessYes lt p q p
  · rw [ite_eq_right lt]
    exact lessNo (Nat.le_of_not_lt lt) p q (unaryComp .succ _ xs p)

def substVar (i j : Nat) (t : Term n) :
    Proof Δ (.eq (Action.term (.inst t) (.numeral j) (var i))
      (if i < j then var i else if j < i then var (i-1) else raised j t)) := by
  let xs := triple Substitution.step (var i) (.numeral j) t
  have s := source (Δ := Δ) (parameter t) (var i) (.numeral j)
  have p := lift (MP.right s)
  have q := lift (depth (Δ := Δ) (parameter t) (var i) (.numeral j))
  have z : Proof Δ (.eq (.app (.zero 3) xs) .zero) := .equation (.zero xs)
  refine (substOpen _ _ _).eqTrans (takeZero _ Substitution.variableP _ xs (lift (MP.left s)) ?_)
  by_cases lt : i < j
  · rw [ite_eq_left lt]
    exact lessYes lt p q (pairAt z p)
  · rw [ite_eq_right lt]
    refine lessNo (Nat.le_of_not_lt lt) p q ?_
    by_cases gt : j < i
    · rw [ite_eq_left gt]
      exact lessYes gt q p (pairAt z ((unaryComp .pred _ xs p).eqTrans (predLiteral i)))
    · rw [ite_eq_right gt]
      exact lessNo (Nat.le_of_not_lt gt) q p
        (binaryComp Substitution.raise _ (.proj 2) xs q (.equation (.proj 2 xs)))

end TimeTravelZF.Arithmetic.Certificate.Walk
