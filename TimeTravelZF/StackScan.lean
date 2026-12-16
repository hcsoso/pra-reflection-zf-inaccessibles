import TimeTravelZF.PairRange

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}

namespace Script.Scan

def pack (l a b : Term n) := nodeState (.binary .pairCode a b) l
def hd (a : Term n) := Term.unary .leftCode (.unary .pred a)
def tl (a : Term n) := Term.unary .rightCode (.unary .pred a)

def packP {k : Nat} (l a b : Program k) :=
  succ.apply₁ (nodeCode.apply₂ (pairCode.apply₂ a b) l)

def expand (test : Program 3) : Program 2 :=
  let a := leftCode.apply₁ (.proj 0 : Program 2)
  let b := rightCode.apply₁ (.proj 0 : Program 2)
  let l : Program 2 := .proj 1
  let first := fun x : Program 2 => leftCode.apply₁ (pred.apply₁ x)
  let more := fun x : Program 2 => rightCode.apply₁ (pred.apply₁ x)
  let row := test.apply₃ (first l) (first a) (first b)
  let out := packP (more l) (more a) (more b)
  ifZero.apply₃ a (.zero 2) (ifZero.apply₃ b (.zero 2) (gate row (constNat 2 1) out))

def finish (test : Program 3) : Program 3 :=
  let l := pred.apply₁ (.proj 0 : Program 3)
  let input := packP l (.proj 1) (.proj 2)
  (scriptRun (expand test)).apply₂ (Lists.size.apply₁ l) input

def check (test : Program 3) : Program 3 :=
  let z := Program.zero 3
  gate (finish test) (packP z z z) (constNat 3 1)

def result (test : Program 3) (l a b : Term n) :=
  Term.binary (scriptRun (expand test)) (.unary Lists.size l) (pack l a b)

def matchesAt (test : Program 3) (l a b : Term n) :=
  Formula.eq (result test l a b) (pack .zero .zero .zero)

variable {k : Nat} {xs : Fin k → Term n} {l a b : Term n} {u v w : Program k}

def packEq (hl : Proof Δ (.eq (.app u xs) l)) (ha : Proof Δ (.eq (.app v xs) a))
    (hb : Proof Δ (.eq (.app w xs) b)) : Proof Δ (.eq (.app (packP u v w) xs) (pack l a b)) :=
  unaryComp .succ _ xs (binaryComp .nodeCode _ _ xs (binaryComp .pairCode _ _ xs ha hb) hl)

def oneEq (xs : Fin k → Term n) : Proof Δ (.eq (.app (constNat k 1) xs) .one) :=
  unaryComp .succ (.zero k) xs (.equation (.zero xs))

variable (test : Program 3)
def finishEq (l a b : Term n) : Proof Δ (.eq (.ternary (finish test) (.unary .succ l) a b)
    (result test l a b)) := by
  let ys : Fin 3 → Term n := Fin.cases (.unary .succ l) (Fin.cases a (Fin.cases b Fin.elim0))
  have e : Proof Δ (.eq (.app (pred.apply₁ (.proj 0)) ys) l) :=
    (unaryComp .pred (.proj 0) ys (.equation (.proj 0 ys))).eqTrans (predSucc l)
  exact binaryComp (scriptRun (expand test)) _ _ ys (unaryComp Lists.size _ ys e)
    (packEq e (.equation (.proj 1 ys)) (.equation (.proj 2 ys)))

def introCheck (h : Proof Δ (matchesAt test l a b)) :
    Proof Δ (.eq (.ternary (check test) (.unary .succ l) a b) .one) := by
  let ys : Fin 3 → Term n := Fin.cases (.unary .succ l) (Fin.cases a (Fin.cases b Fin.elim0))
  have z : Proof Δ (.eq (.app (.zero 3) ys) .zero) := .equation (.zero ys)
  exact gateIntro (a := finish test) (xs := ys) (finishEq test _ _ _) (packEq z z z) h (oneEq ys)

def elimCheck (h : Proof Δ (.eq (.ternary (check test) (.unary .succ l) a b) .one)) :
    Proof Δ (matchesAt test l a b) := by
  let ys : Fin 3 → Term n := Fin.cases (.unary .succ l) (Fin.cases a (Fin.cases b Fin.elim0))
  have z : Proof Δ (.eq (.app (.zero 3) ys) .zero) := .equation (.zero ys)
  exact .conjLeft (gateElim (a := finish test) (c := constNat 3 1) (xs := ys)
    (finishEq test _ _ _) (packEq z z z) h)

def emptyEq (a b : Term n) : Proof Δ (.eq (result test .zero a b) (pack .zero a b)) :=
  (mapTwo (scriptRun _) sizeNil (.refl _)).eqTrans (runZero _ _)

def emptyCheck : Proof Δ (.eq (.ternary (check test) .one .zero .zero) .one) :=
  introCheck test (emptyEq test _ _)

def emptyOnly (h : Proof Δ (.eq (.ternary (check test) .one a b) .one)) :
    Proof Δ (.conj (.eq a .zero) (.eq b .zero)) := by
  have e := (emptyEq test _ _).symmEq.eqTrans (elimCheck (l := .zero) test h)
  have cells := (predSucc _).symmEq.eqTrans ((mapOne .pred e).eqTrans (predSucc _))
  have first := (pairFields.tailNode _ _).symmEq.eqTrans ((mapOne tailP cells).eqTrans
    (pairFields.tailNode _ _))
  exact .conjIntro ((pairFields.left _ _).symmEq.eqTrans ((mapOne .leftCode first).eqTrans
    (pairFields.left _ _))) ((pairFields.right _ _).symmEq.eqTrans
      ((mapOne .rightCode first).eqTrans (pairFields.right _ _)))

end Script.Scan

end TimeTravelZF.Aux.Replay.Numeric.Internal
