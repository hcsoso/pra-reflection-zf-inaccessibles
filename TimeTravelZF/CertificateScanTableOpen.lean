import TimeTravelZF.CertificateScanTableChildren

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Parameter.ScanTable
open Program PRLogic PRA
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open TreeScan TreeScan.Travel
variable {n : Nat} {Δ : List (Formula n)} {slot : Slot 2}
variable {i j x y z : Term n}
set_option maxHeartbeats 600000
set_option pp.maxSteps 330

open Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded
open Dynamic.Session.UnaryRead (gateResult evaluate live)
open Script.Scan
variable {q : Program 3} {g : Term n}

def lookup (q : Program 3) (x j : Term n) :=
  Term.ternary .readTable x (.unary (table (TreeScan.step q)) x) j

def expand (q : Program 3) (x : Term n) :
    ArithmeticRow Δ (.eq (.unary (TreeScan.scan q) x)
      (.ternary .ifZero x .zero (.ternary q x (lookup q x (TreeScan.lhs x))
        (lookup q x (TreeScan.rhs x))))) := by
  let f := TreeScan.step q
  let σ : Fin 2 → Term n := Fin.cases x (Fin.cases (.unary (table f) x) Fin.elim0)
  have a := ArithmeticRow.project (Δ := Δ) σ 0
  have t := ArithmeticRow.project (Δ := Δ) σ 1
  have hdEq := (ArithmeticRow.unaryApp headP a).eqTrans
    (ArithmeticRow.unaryApp .rightCode (ArithmeticRow.refl (.unary .pred x)))
  have l := ArithmeticRow.ternaryApp .readTable a t (.unaryApp .leftCode hdEq)
  have r := ArithmeticRow.ternaryApp .readTable a t (.unaryApp .rightCode hdEq)
  have z : ArithmeticRow Δ (.eq (.app (.zero 2) σ) .zero) := ⟨.equation (.zero σ),fun _ _ => trivial⟩
  exact .eqTrans (run f x) (.ternaryApp .ifZero a z (.ternaryApp q a l r))

def both (gt : 3 < slot.arity) (q : Program 3) (x : Term n) {a b c d : Term n}
    (l : Procedure slot Δ (.eq a b)) (r : Procedure slot Δ (.eq c d)) :
    Procedure slot Δ (.eq (.ternary q x a c) (.ternary q x b d)) := by
  refine .impElim (.impElim (.small gt (.impIntro (.impIntro ?_))) l) r
  exact ⟨mapThree q (.refl x) (.logical (.premise (.succ .zero))) (.logical (.premise .zero)),
    fun _ _ => Slot.mapThreeSafe q trivial trivial trivial⟩

def openScan (space : Space slot) (q : Program 3) (x : Term n)
    (h : Procedure slot Δ (nonzeroTerm x)) :
    Procedure slot Δ (.eq (.unary (TreeScan.scan q) x) (TreeScan.localRule q x)) := by
  let y := Term.ternary q x (lookup q x (TreeScan.lhs x)) (lookup q x (TreeScan.rhs x))
  have a := (dataAt (Δ := Δ) space x .zero y).conjRight.impElim h
  have l := read space.toRoom (TreeScan.step q) a.conjLeft.conjLeft
  have r := read space.toRoom (TreeScan.step q) a.conjLeft.conjRight
  exact .chainEq space.wide (.small space.wide (expand q x))
    (.chainEq space.wide a.conjRight (both space.wide q x l r))

/-- The root test sees the two actual child scans under the original scanner.
No decoding equation for the scanner parameter is used. -/
def root (space : Space slot) (p : Procedure slot Δ (TreeScan.provesAt q x g)) :
    Procedure slot Δ (TreeScan.enabled q q x g) := by
  have gt := space.wide
  have h := (dataAt (Δ := Δ) space x g (.unary (TreeScan.scan q) x)).conjLeft.impElim
    (.chainEq gt (.small gt (evaluate q x g).symmEq) p)
  have e := openScan space q x (live gt q x g p)
  exact join gt h.conjLeft (.chainEq gt (.symm gt e) h.conjRight)

end TimeTravelZF.Arithmetic.Certificate.Parameter.ScanTable
