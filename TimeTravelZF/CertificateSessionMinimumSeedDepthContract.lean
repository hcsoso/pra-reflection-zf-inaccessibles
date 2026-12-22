import TimeTravelZF.CertificateSessionMinimumSeedDepthEmit
set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.SeedDescent.DepthFold
open Program PRLogic PRA Scan Scan.MP Assembly
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open Aux.Replay.Numeric.Internal.TreeScan.Travel.Agreement hiding project
open Indexed (X W fetch scan)
open Translation (split lhsLt rhsLt)
open ClaimCode.Path.ArithmeticRead.Traverse (call callEq five)
variable {n : Nat} {Δ : List (Formula n)}
variable {m d x y z i t : Term n} {s f g : Program 2}
set_option maxHeartbeats 650000

open TreeScan.Travel (pair)
open Bounds (inTerm inAtom inForm)

structure Blueprint where
  variableAt : Term 6
  literal : Term 6
  successor : Term 6
  plus : Term 6
  times : Term 6
  same : Term 6
  less : Term 6
  atomic : Term 6
  negative : Term 6
  bothAt : Term 6
  existsAt : Term 6

def Blueprint.rules (b : Blueprint) : Rules :=
  let t := choose 0 (leaf (single b.variableAt)) (choose 1 (leaf (single b.literal))
    (choose 2 (unary (single b.successor)) (choose 3 (both (double b.plus)) (both (double b.times)))))
  let a := choose 0 (leaf (relation b.same t)) (leaf (relation b.less t))
  ⟨single b.variableAt,single b.literal,single b.successor,double b.plus,double b.times,
    relation b.same t,relation b.less t,inputAtom b.atomic a,single b.negative,double b.bothAt,
    single b.existsAt⟩

structure Contract where
  term : Check
  atom : Check
  form : Check

namespace Contract
variable (c : Contract) (b : Blueprint)

def tests : Tests :=
  ⟨c.term.test b.rules.termStep,c.atom.test b.rules.atomStep,c.form.test b.rules.formStep⟩

def clause (guard : Formula 6) (out : Check) (x code : Term 6) :=
  Formula.imp guard (out.accepts (.var 0) (.var 1) x code)

structure Cases where
  variableAt : Proof [] (clause (lower (room (.var 0) (.var 1)) (.unary .succ (.var 2))) c.term (cons (.numeral 0) (.var 2)) b.variableAt)
  literal : Proof [] (clause (.eq (.var 2) .zero) c.term (cons (.numeral 1) (.var 2)) b.literal)
  successor : Proof [] (clause (.conj (inTerm (room (.var 0) (.var 1)) (.var 2)) (c.term.accepts (.var 0) (.var 1) (.var 2) (.var 4))) c.term (cons (.numeral 2) (.var 2)) b.successor)
  plus : Proof [] (clause (.conj (inTerm (room (.var 0) (.var 1)) (.var 2)) (.conj (inTerm (room (.var 0) (.var 1)) (.var 3))
      (.conj (c.term.accepts (.var 0) (.var 1) (.var 2) (.var 4)) (c.term.accepts (.var 0) (.var 1) (.var 3) (.var 5))))) c.term (split (.numeral 3) (.var 2) (.var 3)) b.plus)
  times : Proof [] (clause (.conj (inTerm (room (.var 0) (.var 1)) (.var 2)) (.conj (inTerm (room (.var 0) (.var 1)) (.var 3))
      (.conj (c.term.accepts (.var 0) (.var 1) (.var 2) (.var 4)) (c.term.accepts (.var 0) (.var 1) (.var 3) (.var 5))))) c.term (split (.numeral 4) (.var 2) (.var 3)) b.times)
  same : Proof [] (clause (.conj (inTerm (room (.var 0) (.var 1)) (.var 2)) (.conj (inTerm (room (.var 0) (.var 1)) (.var 3))
      (.conj (c.term.accepts (.var 0) (.var 1) (.var 2) (.var 4)) (c.term.accepts (.var 0) (.var 1) (.var 3) (.var 5))))) c.atom (split (.numeral 0) (.var 2) (.var 3)) b.same)
  less : Proof [] (clause (.conj (inTerm (room (.var 0) (.var 1)) (.var 2)) (.conj (inTerm (room (.var 0) (.var 1)) (.var 3))
      (.conj (c.term.accepts (.var 0) (.var 1) (.var 2) (.var 4)) (c.term.accepts (.var 0) (.var 1) (.var 3) (.var 5))))) c.atom (split (.numeral 1) (.var 2) (.var 3)) b.less)
  atomic : Proof [] (clause (.conj (inAtom (room (.var 0) (.var 1)) (.var 2)) (c.atom.accepts (.var 0) (.var 1) (.var 2) (.var 4))) c.form (cons (.numeral 0) (.var 2)) b.atomic)
  negative : Proof [] (clause (.conj (inForm (room (.var 0) (.var 1)) (.var 2)) (c.form.accepts (.var 0) (.var 1) (.var 2) (.var 4))) c.form (cons (.numeral 1) (.var 2)) b.negative)
  bothAt : Proof [] (clause (.conj (inForm (room (.var 0) (.var 1)) (.var 2)) (.conj (inForm (room (.var 0) (.var 1)) (.var 3))
      (.conj (c.form.accepts (.var 0) (.var 1) (.var 2) (.var 4)) (c.form.accepts (.var 0) (.var 1) (.var 3) (.var 5))))) c.form (split (.numeral 2) (.var 2) (.var 3)) b.bothAt)
  existsAt : Proof [] (clause (.conj (inForm (room (.var 0) (.unary .succ (.var 1))) (.var 2)) (c.form.accepts (.var 0) (.unary .succ (.var 1)) (.var 2) (.var 4))) c.form (cons (.numeral 3) (.var 2)) b.existsAt)

end Contract
end TimeTravelZF.Arithmetic.Certificate.SeedDescent.DepthFold
