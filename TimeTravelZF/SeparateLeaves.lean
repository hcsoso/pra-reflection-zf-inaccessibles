import TimeTravelZF.SeparateFragment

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
def cell (j : Nat) (a g : Term n) := Stock.cellTerm .zero (tagTerm j a) g .zero .zero

def need (g a : Term n) : List (Program 1) → Formula n
  | [] => .eq .one .one
  | u :: us => .conj (present g (.unary u a)) (need g a us)

def checks : List (Program 1) → Program 3
  | [] => constNat 3 1
  | u :: us => gate (contextMember.apply₂ contextP (u.apply₁ argumentP)) (constNat 3 1) (checks us)

def rule (j : Nat) (keys : List (Program 1)) :=
  gate current (cellP 0 (fixed j argumentP) contextP (.zero 3) (.zero 3)) (checks keys)

def checkEq (keys : List (Program 1)) {ys : Fin 3 → Term n}
    (ea : Proof Δ (.eq (.app argumentP ys) a)) (eg : Proof Δ (.eq (.app contextP ys) b)) :
    Tests Δ ys (checks keys) (need b a keys) := by
  match keys with
  | [] => exact finalTest (oneEq ys)
  | u :: us =>
    exact guardTest
      (binaryComp .contextMember _ _ ys eg (unaryComp u _ ys ea)) (oneEq ys) (checkEq us ea eg)

def test (j : Nat) (keys : List (Program 1)) (z y w : Term n)
    (ea : Proof Δ (.eq (argument z) a)) (eg : Proof Δ (.eq (ctx z) b)) :
    Tests Δ (input z y w) (rule j keys) (.conj (.eq z (cell j a b)) (need b a keys)) := by
  let ys := input z y w
  have i := currentEq (Δ := Δ) z y w
  have v := (readCtx i).eqTrans eg
  have h := (argumentEq z y w).eqTrans ea
  have zero : Proof Δ (.eq (.app (.zero 3) ys) .zero) := .equation (.zero ys)
  exact guardTest i (buildCell 0 (fixedEq j h) v zero zero) (checkEq keys h v)

variable {j : Nat} {keys : List (Program 1)}

def intro (path : Includes (rule j keys) q) (h : Proof Δ (need b a keys)) :
    Proof Δ (provesAt q (cell j a b) b) :=
  cellIntro path ((test j keys (cell j a b) _ _ (cellArgument _ _ _ _ _ _) (cellContext _ _ _ _ _)).intro
    (.conjIntro (.refl _) h))

def elim (h : Proof Δ (enabled (rule j keys) q x b)) :
    Proof Δ (.conj (.eq x (cell j (argument x) b)) (need b (argument x) keys)) :=
  (test j keys x _ _ (.refl _) (.conjLeft h)).elim (.conjRight h)

def quoted (path : Includes (rule j keys) q)
    (op : Proof Δ (.eq (.app p xs) (tagTerm j a)))
    (h : Proof Δ (need (.app g xs) a keys)) :
    Proof Δ (Checked q xs (cellP 0 p g (constNat 2 0) (constNat 2 0)) g) := by
  have z := numeralEquation (Δ := Δ) xs 0
  have e := buildCell 0 op (Proof.refl (.app g xs)) z z
  exact transport ((mapOne lowerCode e).eqTrans (lowerLeaf _ _)) (.refl _) (intro path h)

def first : Program 1 := .leftCode
def next : Program 1 := leftCode.apply₁ rightCode
def last : Program 1 := rightCode.apply₁ rightCode
def rel (j : Nat) (u v : Program 1) := fixed j (pairCode.apply₂ u v)
def transKeys := [rel 2 first next,rel 2 next last,fixed 8 (rel 2 first last)]
def edgeKeys := [rel 1 first .rightCode,fixed 8 (rel 2 first .rightCode)]
def roofKeys :=
  let z := constNat 1 0
  let t := fun p => rel 2 (succ.apply₁ p) z
  let both := fun x y : Program 1 => rel 9 x y
  [fixed 8 (fixed 10 (both (fixed 3 z) (both (t .leftCode) (t .rightCode))))]
def insertKeys := [fixed 3 next,rel 2 first next,fixed 8 TriggerKeys.insertKey]

def rules (extra : Program 3) := eitherP (rule 10 transKeys)
  (eitherP (rule 11 edgeKeys) (eitherP (rule 17 roofKeys) (eitherP (rule 18 insertKeys) extra)))

structure Paths (q : Program 3) where
  trans : Includes (rule 10 transKeys) q
  edge : Includes (rule 11 edgeKeys) q
  common : Includes (rule 17 roofKeys) q
  insert : Includes (rule 18 insertKeys) q

def paths (extra : Program 3) : Paths (Clauses.checker (rules extra)) where
  trans := Clauses.moreRules (.first .here)
  edge := Clauses.moreRules (.second (.first .here))
  common := Clauses.moreRules (.second (.second (.first .here)))
  insert := Clauses.moreRules (.second (.second (.second (.first .here))))

end Leaf

end TreeScan.Separate

end TimeTravelZF.Aux.Replay.Numeric.Internal
