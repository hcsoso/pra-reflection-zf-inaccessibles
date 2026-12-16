import TimeTravelZF.RaiseBases

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}


namespace TreeScan.Keep
open Script.Scan Lowering Single

/-- The retained list has the indicated length. Each entry must occur
in the larger context, including when several entries coincide. -/
def included (g : Term n) : Nat → Term n → Formula n
  | 0, u => .eq u .zero
  | m+1, u => .conj (.eq u (push (hd u) (tl u)))
      (.conj (present g (hd u)) (included g m (tl u)))

def checkList : Nat → Program 3 → Program 3
  | 0, u => gate u (.zero 3) (constNat 3 1)
  | m+1, u => gate u (nodeCode.apply₂ (tagP u) (bodyP u))
      (gate (contextMember.apply₂ contextP (tagP u)) (constNat 3 1) (checkList m (bodyP u)))

def checkEq (m : Nat) {xs : Fin 3 → Term n} {u g : Term n} {p : Program 3}
    (e : Proof Δ (.eq (.app p xs) u)) (v : Proof Δ (.eq (.app contextP xs) g)) :
    Tests Δ xs (checkList m p) (included g m u) := by
  match m with
  | 0 =>
    have z : Proof Δ (.eq (.app (.zero 3) xs) .zero) := .equation (.zero xs)
    exact ⟨fun h => gateIntro e z h (oneEq xs), fun h => .conjLeft (gateElim e z h)⟩
  | m+1 =>
    have a := firstEq e
    have b := moreEq e
    exact guardTest e (binaryComp .nodeCode _ _ xs a b)
      (guardTest (binaryComp .contextMember _ _ xs v a) (oneEq xs) (checkEq m b v))

def rule (m : Nat) : Program 3 :=
  gate current (cellP 1 (fixed 1 argumentP) contextP leftP (.zero 3))
    (gate (contextOf.apply₁ leftP) argumentP
      (gate (.proj 1) (constNat 3 1) (checkList m argumentP)))

def test (m : Nat) (x u g l y z : Term n)
    (ea : Proof Δ (.eq (argument x) u)) (eg : Proof Δ (.eq (ctx x) g))
    (el : Proof Δ (.eq (lhs x) l)) :
    Tests Δ (input x y z) (rule m)
      (.conj (.eq x (unaryCell 1 u g l)) (.conj (.eq (ctx l) u)
        (.conj (.eq y .one) (included g m u)))) := by
  let xs := input x y z
  have i := currentEq (Δ := Δ) x y z
  have v := (readCtx i).eqTrans eg
  have b := (leftEq x y z).eqTrans el
  have a := (argumentEq x y z).eqTrans ea
  have zero : Proof Δ (.eq (.app (.zero 3) xs) .zero) := .equation (.zero xs)
  have left : Proof Δ (.eq (.app (.proj 1) xs) y) := .equation (.proj 1 xs)
  exact guardTest i (buildCell 1 (fixedEq 1 a) v b zero)
    (guardTest (readCtx b) a (guardTest left (oneEq xs) (checkEq m a v)))

variable {m : Nat} {q : Program 3} {x y a g u l : Term n}

def intro (path : Includes (rule m) q) (sub : Proof Δ (included g m u))
    (ok : Proof Δ (provesAt q l u)) : Proof Δ (provesAt q (unaryCell 1 u g l) g) := by
  have h := recover ok
  exact cellIntro path ((test m (unaryCell 1 u g l) u g l _ _ (cellArgument _ _ _ _ _ _)
    (cellContext _ _ _ _ _) (cellLeft _ _ _ _ _)).intro
      (.conjIntro (.refl _) (.conjIntro (.conjLeft h) (.conjIntro (.conjRight h) sub))))

def elim (h : Proof Δ (enabled (rule m) q x g)) :
    Proof Δ (.conj (.eq x (unaryCell 1 (argument x) g (lhs x)))
      (.conj (included g m (argument x)) (provesAt q (lhs x) (argument x)))) := by
  have s := (test m x (argument x) g (lhs x) _ _ (.refl _) (.conjLeft h) (.refl _)).elim (.conjRight h)
  have v := Proof.conjRight s
  have w := Proof.conjRight v
  exact .conjIntro (.conjLeft s) (.conjIntro (.conjRight w) (enter (.conjLeft w) (.conjLeft v)))

def move (m : Nat) {x y : Term n} (e : Proof Δ (.eq x y)) (h : Proof Δ (included g m x)) :
    Proof Δ (included g m y) := by
  match m with
  | 0 => exact e.symmEq.eqTrans h
  | m+1 =>
    have a := mapOne .leftCode (mapOne .pred e)
    have b := mapOne .rightCode (mapOne .pred e)
    have rest := Proof.conjRight h
    exact .conjIntro (e.symmEq.eqTrans ((Proof.conjLeft h).eqTrans (mapTwo .nodeCode a b)))
      (.conjIntro (memTransport (.refl _) a.symmEq (.conjLeft rest)) (move m b (.conjRight rest)))

def cons (mem : Proof Δ (present g a)) (sub : Proof Δ (included g m u)) :
    Proof Δ (included g (m+1) (push a u)) := by
  have e := headEq (Δ := Δ) a u
  have t := tailEq (Δ := Δ) a u
  exact .conjIntro (mapTwo .nodeCode e t).symmEq
    (.conjIntro (memTransport (.refl _) e mem) (move m t.symmEq sub))

def weaken {p v : Program 2} {xs : Fin 2 → Term n} (path : Includes (rule m) q)
    (e : Proof Δ (.eq (.app p xs) l)) (f : Proof Δ (.eq (.app v xs) g))
    (sub : Proof Δ (included g m u)) (ok : Proof Δ (rawAt q l u)) :
    Proof Δ (rawAt q (.app (Source.weakenP p v) xs) g) := by
  have c := (unaryComp .rightCode _ xs (unaryComp .rightCode _ xs (firstEq e))).eqTrans
    (rawContext ok)
  have z := buildCell 1 (fixedEq 1 c) f e (numeralEquation xs 0)
  exact transport ((mapOne lowerCode z).eqTrans (lowerPass 1 (by decide) _ _ _))
    (.refl _) (intro path sub ok)

end TreeScan.Keep
end TimeTravelZF.Aux.Replay.Numeric.Internal
