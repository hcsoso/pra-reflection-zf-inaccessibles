import TimeTravelZF.CounterInstance
set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

namespace Script.Counter
open Script.Scan TreeScan
variable {n : Nat} {Δ : List (Formula n)} {p a l t x y s d : Term n}

namespace Numerals
open Rename
variable {r k i j u v : Term n} {f : Program 2}


def baseAt (x : Term n) := shapeTerm 0 (slots x) (ZF.Omega.zero 0)
def relAt (x : Term n) := shapeTerm 0 (extend (slots x)) (ZF.Omega.successor 0 1)
def blockAt (i x : Term n) := block (num (.unary .pred i)) (relAt x)

def resultZero (i : Term n) : Proof Δ (.eq (num i) (result i .zero)) := by
  have e := substAt (Δ := Δ) (num i) .zero
  exact (fixed (initial _ _) e).symmEq.eqTrans (action (initial _ _) e)

def shiftMatch (a x : Term n) :
    Matches Δ liftIndex a (Rename.key a .zero) 1 (slots x) (slots (.unary .succ x)) :=
  fun _ _ => liftAt _ _

def shiftBase (x : Term n) :
    Proof Δ (.eq (.unary formulaLift (baseAt x)) (baseAt (.unary .succ x))) :=
  (liftStart _).eqTrans ((pureAction liftIndex).onTemplate _
    (ZF.Omega.scoped_zero (by decide : 0 < 1)) (initial _ _) (shiftMatch _ x))

def shiftBlock (i x : Term n) :
    Proof Δ (.eq (.unary formulaLift (blockAt i x)) (blockAt i (.unary .succ x))) := by
  let a := blockAt i x
  have room := initial (Δ := Δ) a .zero
  have sub := downRoom room
  have m := (shiftMatch (Δ := Δ) a x).more (room.deeper (bodySmaller _ _))
  have e := (pureAction liftIndex).onTemplate _ (ZF.Omega.scoped_successor
    (by decide : 0 < 2) (by decide : 1 < 2)) (sub.below (rightSmaller _ _ _)) m
  have h := fixed (leftRoom room) (downZero liftIndex room)
  exact (liftStart _).eqTrans ((atExists _ _ _ _ room.fits).eqTrans
    (mapTwo .nodeCode (.refl _) ((atJoin _ _ _ _ _ sub.fits).eqTrans (joinEq h e))))

def onZero (x : Term n) (e : Proof Δ (.eq i .zero)) :
    Proof Δ (.eq (result i x) (baseAt x)) :=
  (mapThree .ifZero e (.refl _) (.refl _)).eqTrans (zeroBranch _ _)

def onSucc (x : Term n) (e : Proof Δ (.eq i (.unary .succ j))) :
    Proof Δ (.eq (result i x) (blockAt i x)) :=
  (mapThree .ifZero e (.refl _) (.refl _)).eqTrans (succBranch _ _ _)

def shiftResult (i x : Term n) :
    Proof Δ (.eq (.unary formulaLift (result i x)) (result i (.unary .succ x))) := by
  refine casesOf (P := .eq i .zero) (Q := .eq i (.unary .succ (.unary .pred i))) (zeroCases i) ?_ ?_
  · exact (mapOne formulaLift (onZero _ assumeEq)).eqTrans
      ((shiftBase x).eqTrans (onZero _ assumeEq).symmEq)
  · exact (mapOne formulaLift (onSucc _ assumeEq)).eqTrans
      ((shiftBlock i x).eqTrans (onSucc _ assumeEq).symmEq)

def Values (Δ : List (Formula n)) (g : Term n) (xs : List (Term n)) :=
  ∀ (j : Nat) (i : Term n), xs[j]? = some i → Proof Δ (present g (result i (.numeral j)))

def noneHere (g : Term n) : Values Δ g [] := by
  intro j i h
  simp at h

variable {g : Term n} {xs : List (Term n)}

def addHead (x : Term n) (h : Values Δ g xs) : Values Δ (TreeScan.push x g) xs :=
  fun j i e => presentTail _ (h j i e)

def introduce (h : Values Δ g xs) (mem : Proof Δ (present (inside x y g) (num i))) :
    Values Δ (inside x y g) (i :: xs) := by
  intro j y e
  match j with
  | 0 =>
    have eq : i = y := Option.some.inj e
    subst y
    exact memTransport (.refl _) (resultZero _).symmEq mem
  | j+1 => exact keepInside _ _ (h j y e) (shiftResult _ _)

def accumulated (a : Term n) : (ys : List (Term n)) → {d g : Term n} → {xs : List (Term n)} →
    Values Δ g xs → Values Δ (atBody a ys d g).context (ys.reverse ++ xs)
  | [], _, _, _, h => h
  | y :: ys, d, _, _, h => by
    rw [List.reverse_cons,List.append_assoc,List.singleton_append]
    exact accumulated a ys (d := .unary .succ d)
      (introduce (x := num y) (y := bindRev a ys) h (presentHead _ _))

def openingValues (a : Term n) (xs : List (Term n)) (g : Term n) :
    Values Δ (opened a xs g).context xs.reverse := by
  have h := accumulated (Δ := Δ) a xs (d := .one)
    (noneHere (inside omegaCode (bindRev a xs) g))
  rw [List.append_nil] at h
  exact h

end Numerals

end Script.Counter
end TimeTravelZF.Aux.Replay.Numeric.Internal
