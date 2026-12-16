import TimeTravelZF.SeparateLeaves

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}


namespace TreeScan.Separate
open Script.Scan ZF.Bisimulation Lowering Witness
open Source.Family (arg lawP atom comparisonP)
open Source.Schema (selectP selectMatrix liftRaw extract single)
open Source.Skeleton (selectRaw)
open Source.Clause (extend renderP)
local notation "C" => Source.Matrix.cons

variable {a b x y d k : Term n} {xs : Fin 2 → Term n}
variable {p u v g h f l : Program 2} {q : Program 3}

namespace Leaf
open Source.Quote (form op)
open Source.Skeleton (instr)
def carry {p q : Program 3} (m : Nat) (h : Includes p q) : Includes p (Witness.append m q) :=
  match m with
  | 0 => h
  | m+1 => .second (carry m h)

def active (extra : Program 3) : Paths (Witness.checker (rules extra)) where
  trans := Clauses.moreRules (carry 10 (.first .here))
  edge := Clauses.moreRules (carry 10 (.second (.first .here)))
  common := Clauses.moreRules (carry 10 (.second (.second (.first .here))))
  insert := Clauses.moreRules (carry 10 (.second (.second (.second (.first .here)))))

def atKey {w : Program 1} (e : Proof Δ (.eq (.unary w a) x))
    (f : Proof Δ (.eq (.app p xs) x)) (h : Proof Δ (Has xs g p)) :
    Proof Δ (present (.app g xs) (.unary w a)) :=
  memTransport (.refl _) (e.eqTrans f.symmEq) h

def negativeKey {w : Program 1} (e : Proof Δ (.eq (.unary w a) x))
    (f : Proof Δ (.eq (.app p xs) x)) (h : Proof Δ (Has xs g (fixed 8 p))) :
    Proof Δ (present (.app g xs) (.unary (fixed 8 w) a)) :=
  atKey (fixedEq 8 e) (fixedEq 8 f) h

def pair (i j : Nat) := Term.binary (n := n) .pairCode (.numeral i) (.numeral j)
def triple (i j k : Nat) := Term.binary (n := n) .pairCode (.numeral i) (pair j k)
def tag (j : Nat) {ys : Fin 1 → Term n} {u v : Program 1}
    (l : Proof Δ (.eq (.app u ys) a)) (r : Proof Δ (.eq (.app v ys) b)) :
    Proof Δ (.eq (.app (rel j u v) ys) (joinCode j a b)) :=
  fixedEq j (binaryComp .pairCode _ _ ys l r)

def edge (path : Paths q) (i j : Nat) (pos : Proof Δ (Has xs g (form (.mem i j))))
    (neg : Proof Δ (Has xs g (form (F.prec i j).neg))) :
    Proof Δ (Checked q xs (cellP 0 (op (.edge i j)) g (constNat 2 0) (constNat 2 0)) g) := by
  let ys : Fin 1 → Term n := Fin.cases (pair i j) Fin.elim0
  have l : Proof Δ (.eq (.app .leftCode ys) (.numeral i)) := pairFields.left _ _
  have r : Proof Δ (.eq (.app .rightCode ys) (.numeral j)) := pairFields.right _ _
  exact quoted path.edge (fixedEq 11 (binaryComp .pairCode _ _ xs (numeralEquation xs i)
    (numeralEquation xs j))) (.conjIntro (atKey (tag 1 l r) (rawEq xs i j) pos)
      (.conjIntro (negativeKey (tag 2 l r) (precEq xs i j) neg) (.refl _)))

def trans (path : Paths q) (i j k : Nat) (ij : Proof Δ (Has xs g (form (F.prec i j))))
    (jk : Proof Δ (Has xs g (form (F.prec j k)))) (ik : Proof Δ (Has xs g (form (F.prec i k).neg))) :
    Proof Δ (Checked q xs (cellP 0 (op (.trans i j k)) g (constNat 2 0) (constNat 2 0)) g) := by
  let ys : Fin 1 → Term n := Fin.cases (triple i j k) Fin.elim0
  have l : Proof Δ (.eq (.app .leftCode ys) (.numeral i)) := pairFields.left _ _
  have t : Proof Δ (.eq (.app .rightCode ys) (pair j k)) := pairFields.right _ _
  have u := (unaryComp .leftCode _ ys t).eqTrans (pairFields.left _ _)
  have v := (unaryComp .rightCode _ ys t).eqTrans (pairFields.right _ _)
  exact quoted path.trans (fixedEq 10 (binaryComp .pairCode _ _ xs (numeralEquation xs i)
    (binaryComp .pairCode _ _ xs (numeralEquation xs j) (numeralEquation xs k))))
    (.conjIntro (atKey (tag 2 l u) (precEq xs i j) ij)
      (.conjIntro (atKey (tag 2 u v) (precEq xs j k) jk)
        (.conjIntro (negativeKey (tag 2 l v) (precEq xs i k) ik) (.refl _))))

end Leaf

end TreeScan.Separate

end TimeTravelZF.Aux.Replay.Numeric.Internal
