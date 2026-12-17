import TimeTravelZF.CounterMultiplication

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

namespace Script.Counter
open Script.Scan TreeScan
variable {n : Nat} {Δ : List (Formula n)} {p a l t x y s d : Term n}

namespace Evaluation
open TreeScan.Travel.Inputs
open TreeScan.Travel.Agreement.ProofTree.Depth.Ledger.Seal.Back.Uniform
variable {g b q w : Term n} {xs : List (Term n)} {P Q : Formula n}

open Template
variable {ρ : Rename.Slots n} {Γ Ω : List Pattern} {A : Pattern}

namespace Graph
open Extension
variable {B : Pattern} {m i j : Nat}


namespace Binary
open Graph.Trace
variable {X Y Z u v r : Nat}

namespace Code
variable {mul up : Bool} {x' y' z z' : Term n}

def eval (mul : Bool) (x y : Term n) :=
  if mul then Term.binary .mul x y else Term.binary .add x y

def labels (mul : Bool) (x y : Term n) : Rename.Slots n
  | 0 => x
  | 1 => y
  | 2 => eval mul x y
  | _+3 => .binary .add (eval mul x y) x

def static (mul up : Bool) : Term n :=
  atomCode (if up then exactTrace mul 2 1 0 else loose mul 2 1 0)

def body (mul up : Bool) (x y z : Term n) :=
  let t := static (n := n) mul up
  let e := if up then sourceJoin z (negCode t) else sourceJoin t (negCode z)
  existsCode (existsCode (existsCode (sourceJoin x (sourceJoin y e))))

def claim (mul up : Bool) (x y : Term n) :=
  body mul up (Numerals.result x (.numeral 2)) (Numerals.result y .one)
    (Numerals.result (eval mul x y) .zero)

def fixed : Pattern → Bool
  | .eq .. | .mem .. => true
  | .value .. => false
  | .ex a | .neg a => fixed a
  | .conj a b => fixed a && fixed b

theorem independent (ρ v : Rename.Slots n) (A : Pattern) (h : fixed A = true) :
    Pattern.code ρ v A = Pattern.code Term.numeral v A := by
  induction A generalizing v with
  | eq | mem => rfl
  | value => contradiction
  | neg _ ih | ex _ ih => simp only [Pattern.code,ih _ h]
  | conj _ _ ih jh =>
    simp only [fixed,Bool.and_eq_true] at h
    rw [Pattern.code,Pattern.code,ih _ h.1,jh _ h.2]

theorem liftLit : Rename.extend (Term.numeral (n := n)) = Term.numeral := by
  funext j
  cases j <;> rfl

theorem towardCode (ρ : Rename.Slots n) (mul up : Bool) (A B C : Pattern) :
    Pattern.code ρ Term.numeral (toward mul up A B C) =
      body mul up (Pattern.code ρ Term.numeral A) (Pattern.code ρ Term.numeral B)
        (Pattern.code ρ Term.numeral C) := by
  cases up
  · simp only [toward,triple,Pattern.code,liftLit,Bool.false_eq_true,↓reduceIte]
    rw [independent ρ _ (loose mul 2 1 0) (by cases mul <;> decide)]
    rfl
  · simp only [toward,triple,Pattern.code,liftLit,↓reduceIte]
    rw [independent ρ _ (exactTrace mul 2 1 0) (by cases mul <;> decide)]
    rfl

theorem raw (mul up : Bool) (x y : Term n) :
    Pattern.code (labels mul x y) Term.numeral (bad mul up 0 1 2) = claim mul up x y := by
  unfold bad
  rw [towardCode]
  rfl

def bodyEq (mul up : Bool) (a : Proof Δ (.eq x x')) (b : Proof Δ (.eq y y'))
    (c : Proof Δ (.eq z z')) :
    Proof Δ (.eq (body mul up x y z) (body mul up x' y' z')) := by
  refine mapTwo .nodeCode (.refl _) (mapTwo .nodeCode (.refl _) (mapTwo .nodeCode
    (.refl _) (Numerals.joinEq a (Numerals.joinEq b ?_))))
  cases up
  · exact Numerals.joinEq (.refl _) (mapTwo .nodeCode (.refl _) c)
  · exact Numerals.joinEq c (.refl _)

def congr (mul up : Bool) (a : Proof Δ (.eq x x')) (b : Proof Δ (.eq y y')) :
    Proof Δ (.eq (claim mul up x y) (claim mul up x' y')) := by
  refine bodyEq mul up (Conflict.byValue _ a) (Conflict.byValue _ b) (Conflict.byValue _ ?_)
  cases mul
  · exact mapTwo .add a b
  · exact mapTwo .mul a b

def zero (mul up : Bool) (x : Term n) :
    Proof Δ (.eq (claim mul up x .zero)
      (Pattern.code (labels mul x .zero) Term.numeral (baseCase mul up))) := by
  unfold baseCase
  rw [towardCode]
  cases mul
  · have a := bodyEq (Δ := Δ) false up (.refl (Numerals.result x (.numeral 2)))
      (Numerals.onZero .one (.refl .zero)) (Conflict.byValue .zero (addZero x))
    exact a
  · have a := bodyEq (Δ := Δ) true up (.refl (Numerals.result x (.numeral 2)))
      (Numerals.onZero .one (.refl .zero)) (Numerals.onZero .zero (mulZero x))
    exact a

def addStep (up : Bool) (x y : Term n) :
    Proof Δ (.eq (claim false up x (.unary .succ y))
      (Pattern.code (labels false x y) Term.numeral (advanceAdd up))) := by
  have h := bodyEq (Δ := Δ) false up (.refl (Numerals.result x (.numeral 2)))
    (Conflict.succResult y .one)
    ((Conflict.byValue .zero (addSucc x y)).eqTrans (Conflict.succResult _ .zero))
  first | unfold advanceAdd | unfold advanceMul
  rw [towardCode]
  exact h

def mulStep (up : Bool) (x y : Term n) :
    Proof Δ (.eq (claim true up x (.unary .succ y))
      (Pattern.code (labels true x y) Term.numeral (advanceMul up))) := by
  have h := bodyEq (Δ := Δ) true up (.refl (Numerals.result x (.numeral 2)))
    (Conflict.succResult y .one) (Conflict.byValue .zero (mulSucc x y))
  first | unfold advanceAdd | unfold advanceMul
  rw [towardCode]
  exact h

theorem extraCode (up : Bool) (x y : Term n) :
    Pattern.code (labels true x y) Term.numeral (extra up) =
      negCode (claim false up (.binary .mul x y) x) := by
  unfold extra bad
  rw [Pattern.code,towardCode]
  rfl

end Code
end Binary
end Graph

end Evaluation

end Script.Counter
end TimeTravelZF.Aux.Replay.Numeric.Internal
