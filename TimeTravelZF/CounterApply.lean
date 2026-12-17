import TimeTravelZF.CounterOmega
import TimeTravelZF.CounterMatrix
set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

namespace Script.Counter
open Script.Scan TreeScan
variable {n : Nat} {Δ : List (Formula n)} {p a l t x y s d : Term n}

namespace Numerals
open Rename PiOne
variable {b w g q : Term n} {j : Nat} {δ : Signed.Formula}


def testBody (j : Nat) (δ : Signed.Formula) :=
  ZF.Formula.conj (.mem 0 (j+1)) (.neg (ZF.Omega.translate (j+1) δ))

def negative (j : Nat) (δ : Signed.Formula) : Term n :=
  shapeTerm 0 (extend (offset 1)) (testBody j δ)

def matrix (j : Nat) (δ : Signed.Formula) : Term n := matrixCode (j+1) δ

def liftUniversal (ok : (universal δ).arity ≤ j) :
    Proof Δ (.eq (.unary formulaLift (matrixCode j (universal δ)))
      (negCode (existsCode (negative j δ)))) := by
  let a : Term n := matrixCode j (universal δ)
  have m : Matches Δ liftIndex a (Rename.key a .zero) (j+1) Term.numeral (offset 1) :=
    fun i _ => liftAt _ (.numeral i)
  exact (liftStart a).eqTrans ((pureAction liftIndex).onTemplate _
    (ZF.Omega.scoped_translate _ ok) (initial _ _) m)

theorem consOffset : ZF.push (.zero : Term n) (offset 1) = Term.numeral := by
  funext i
  cases i <;> rfl

def instUniversal (ok : (universal δ).arity ≤ j) :
    Proof Δ (.eq (.binary formulaInstantiate (negative j δ) .zero)
      (sourceJoin (memAt (.numeral j)) (negCode (matrix j δ)))) := by
  have sc : (testBody j δ).Scoped (j+1+1) :=
    (ZF.Formula.scoped_ex _ _).mp ((ZF.Formula.scoped_neg _ _).mp
      (ZF.Omega.scoped_translate _ ok))
  have h := Clauses.substitute (Δ := Δ) (testBody j δ) sc (offset 1) .zero
  rw [consOffset] at h
  exact h

def applied (j : Nat) (δ : Signed.Formula) (g : Term n) :=
  consequent (matrix j δ) (TreeScan.push (conditional (memAt (.numeral j)) (matrix j δ)) g)

def useCode (j : Nat) (δ : Signed.Formula) (q : Term n) :=
  instCode (negative j δ) .zero (applyCode (memAt (.numeral j)) (matrix j δ) q)

def four (t : Term n) := Term.unary .succ (.unary .succ (.unary .succ (.unary .succ t)))

def useUniversal (ok : (universal δ).arity ≤ j)
    (sc : Proof Δ (inScope (.unary .succ d) g))
    (h : Proof Δ (present g (negCode (existsCode (negative j δ)))))
    (member : Proof Δ (present g (memAt (.numeral j))))
    (sub : Proof Δ (inScope (.unary .succ d) (applied j δ g)) →
      Proof Δ (segment q (.unary .succ d) (applied j δ g) b t)) :
    Proof Δ (segment (useCode j δ q) (.unary .succ d) g b (four t)) := by
  have fit := firstSlot (Δ := Δ) d
  have eq := instUniversal (Δ := Δ) ok
  have more := useScope sc h fit eq
  exact useAt sc h fit eq (applyImp more (presentHead _ _) (presentTail _ member)
    (sub (consequentScope more (presentHead _ _))))

def introContext (j : Nat) (p g : Term n) :=
  inside (memAt (.numeral j)) (num p) (TreeScan.push (existsNum p (.numeral j)) g)

def proofContext (j : Nat) (δ : Signed.Formula) (p g : Term n) :=
  applied j δ (introContext j p (prepared j g))

def below (j : Nat) (p d g b : Term n) :=
  stack (script p (.numeral j)) d (addNo p (.numeral j) (prepared j g)) b

def combined (j : Nat) (δ : Signed.Formula) (p q : Term n) :=
  prepare j (Counter.join (existsNum p (.numeral j))
    (openCode (memAt (.numeral j)) (num p) (useCode j δ q)) (script p (.numeral j)))

def combinedLength (p t : Term n) :=
  Term.unary .succ (.unary .succ (.unary .succ
    (.binary .add (.unary .succ (.unary .succ (four t))) (total p))))

def atCounterexample (ok : (universal δ).arity ≤ j)
    (scope : Proof Δ (inScope d g)) (omega : Proof Δ (present g (omegaAt j)))
    (h : Proof Δ (present g (matrixCode j (universal δ))))
    (sub : Proof Δ (inScope (.unary .succ d) (proofContext j δ p g)) →
      Proof Δ (segment q (.unary .succ d) (proofContext j δ p g) (below j p d g b) t)) :
    Proof Δ (segment (combined j δ p q) d g b (combinedLength p t)) := by
  refine extract scope omega ?_
  intro sc
  have z : Proof Δ (present (prepared j g) (start (.numeral j))) := presentHead _ _
  have lawHere : Proof Δ (present (prepared j g) (law (.numeral j))) :=
    presentTail _ (presentHead _ _)
  have original : Proof Δ (present (prepared j g) (matrixCode j (universal δ))) :=
    presentTail _ (presentTail _ (presentTail _ (presentTail _ h)))
  have fit := available p sc z
  have right := refuteDenial (p := p) b (scopeCons (negateFit fit) sc)
    (presentTail _ z) (presentTail _ lawHere) (presentHead _ _)
  refine cut fit ?_ right
  have more := scopeCons fit sc
  have fresh := insideScope (x := memAt (.numeral j)) (y := num p) more (presentHead _ _)
  refine openBlock more (presentHead _ _) ?_
  exact useUniversal ok fresh (keepInside _ _ (presentTail _ original) (liftUniversal ok))
    (presentHead _ _) sub

end Numerals

end Script.Counter
end TimeTravelZF.Aux.Replay.Numeric.Internal
