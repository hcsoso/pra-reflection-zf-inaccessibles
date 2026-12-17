import TimeTravelZF.CounterIteration
set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

namespace Script.Counter
open Script.Scan TreeScan
variable {n : Nat} {Δ : List (Formula n)} {p a l t x y s d : Term n}

namespace Numerals
open Rename
variable {r k i j u v : Term n} {f : Program 2}

variable {b g w q : Term n}

def offset (j : Nat) : Rename.Slots n := fun i => .numeral (i+j)
def omegaAt (j : Nat) : Term n := shapeTerm 0 (offset j) (ZF.Omega.leastInductive 0)
def leastBody := ZF.Formula.all (ZF.Formula.imp (ZF.Omega.inductiveSet 0)
  (ZF.Formula.all (ZF.Formula.imp (.mem 0 2) (.mem 0 1))))
def leastPart (j : Nat) : Term n := shapeTerm 0 (offset j) leastBody
def inductiveAt (w : Term n) := sourceJoin (start w) (law w)

theorem omegaShape (j : Nat) : (omegaAt j : Term n) =
    sourceJoin (inductiveAt (.numeral j)) (leastPart j) := by
  unfold omegaAt
  rw [ZF.Omega.leastInductive,shapeTerm,ZF.Omega.inductiveSet,shapeTerm]
  unfold inductiveAt start law base block memAt stepFormula leastPart leastBody
  simp only [ZF.Omega.successor,ZF.Omega.zero,ZF.Formula.all,ZF.Formula.imp,
    ZF.Formula.iff,ZF.Formula.disj,shapeTerm,extend,ZF.push,offset,slots,Nat.zero_add]
  rfl

def offsetLift (j : Nat) :
    Proof Δ (.eq (.unary formulaLift (omegaAt j)) (omegaAt (j+1))) := by
  have m : Matches Δ liftIndex (omegaAt j) (Rename.key (omegaAt j) .zero) 1
      (offset j) (offset (j+1)) := fun i _ => liftAt _ (offset j i)
  exact (liftStart _).eqTrans ((pureAction liftIndex).onTemplate _
    (ZF.Omega.scoped_leastInductive (by decide : 0 < 1)) (initial _ _) m)

def retainOmega (a : Term n) : (xs : List (Term n)) → (j : Nat) → {d g : Term n} →
    Proof Δ (present g (omegaAt j)) →
    Proof Δ (present (atBody a xs d g).context (omegaAt (j + xs.length)))
  | [], _, _, _, h => h
  | x :: xs, j, d, g, h => by
    rw [List.length_cons, show j + (xs.length + 1) = j + 1 + xs.length by omega]
    exact retainOmega a xs (j+1) (d := .unary .succ d)
      (keepInside (num x) (bindRev a xs) h (offsetLift j))

def openedOmega (a : Term n) (xs : List (Term n)) (g : Term n) :
    Proof Δ (present (opened a xs g).context (omegaAt xs.length)) := by
  have h : Proof Δ (present (inside omegaCode (bindRev a xs) g) (omegaAt 0)) :=
    presentHead _ _
  have e := retainOmega a xs 0 (d := .one) h
  rw [Nat.zero_add] at e
  exact e

def unpackCode (a b q : Term n) := TreeScan.push (.numeral 5) (Counter.args a b q)
def addBoth (a b g : Term n) := TreeScan.push a (TreeScan.push b g)

def bothScope (sc : Proof Δ (inScope d g)) (h : Proof Δ (present g (sourceJoin x y))) :
    Proof Δ (inScope d (addBoth x y g)) := by
  have parts := joinScope (memberScope sc h)
  exact scopeCons (.conjLeft parts) (scopeCons (.conjRight parts) sc)

def prepared (j : Nat) (g : Term n) :=
  addBoth (start (.numeral j)) (law (.numeral j))
    (addBoth (inductiveAt (.numeral j)) (leastPart j) g)

def prepare (j : Nat) (q : Term n) :=
  unpackCode (inductiveAt (.numeral j)) (leastPart j)
    (unpackCode (start (.numeral j)) (law (.numeral j)) q)

def extract {j : Nat} (sc : Proof Δ (inScope d g)) (h : Proof Δ (present g (omegaAt j)))
    (sub : Proof Δ (inScope d (prepared j g)) → Proof Δ (segment q d (prepared j g) b t)) :
    Proof Δ (segment (prepare j q) d g b (.unary .succ (.unary .succ t))) := by
  rw [omegaShape] at h
  have more := bothScope sc h
  exact unpack sc h (unpack more (presentHead _ _) (sub (bothScope more (presentHead _ _))))

end Numerals

end Script.Counter
end TimeTravelZF.Aux.Replay.Numeric.Internal
