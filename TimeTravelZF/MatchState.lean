import TimeTravelZF.MatchOrder

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}


namespace TreeScan.Match
open Script.Scan Lowering Single ZF.Bisimulation
open Commute (delta deltaP deltaEq addZeros splitZeros deltaIntro deltaElim boundZero)


structure Params (α : Type) where
  fuel : α
  u : α
  v : α
  x : α
  y : α
  m : α
  r : α
  d : α
  e : α
  flag : α

namespace Params
variable (z : Params (Term n))

def turn := { z with flag := toggle z.flag }
def down : Params (Term n) :=
  { z with
    fuel := Term.unary .pred z.fuel
    r := Term.unary .pred z.r
    d := Term.unary .succ z.d
    e := Term.unary .succ z.e }
def level := Term.binary .sub z.m z.r
def i := Compare.shift z.x z.m z.r
def j := Compare.shift z.y z.m z.r
def first (s : Program 2) (a : Term n) := Rename.entry s a z.fuel z.u
def second (t : Program 2) (a : Term n) := Rename.entry t a z.fuel z.v
def lhs (s t : Program 2) (a : Term n) := pick z.flag (z.first s a) (z.second t a)
def rhs (s t : Program 2) (a : Term n) := pick z.flag (z.second t a) (z.first s a)

end Params

def goal (q : Program 3) (s t : Program 2) (z : Params (Term n)) (a : Term n) :=
  Compare.valid q z.x z.y z.m z.r z.i z.j (z.lhs s t a) (z.rhs s t a)

structure Info (Δ : List (Formula n)) (s t : Program 2) (z : Params (Term n)) (a : Term n) where
  src : Proof Δ (fitsAt z.e a)
  left : Proof Δ (fitsAt z.d (z.lhs s t a))
  right : Proof Δ (fitsAt z.d (z.rhs s t a))
  u : Rename.Room Δ a z.fuel z.u
  v : Rename.Room Δ a z.fuel z.v
  du : Proof Δ (.eq (Rename.depth z.u z.fuel) z.level)
  dv : Proof Δ (.eq (Rename.depth z.v z.fuel) z.level)
  head : Proof Δ (Align.head s t z.x z.y (.unary .rightCode z.u) (.unary .rightCode z.v))
  room : Compare.Room Δ z.x z.y z.m z.r z.i z.j (z.lhs s t a) (z.rhs s t a)

variable {s t : Program 2} {q : Program 3} {z : Params (Term n)} {a b l r : Term n}

def coord (tail : Align.Tail s t) (h : Info Δ s t z a) (x : Term n) :
    Proof Δ (Compare.aligned z.i z.j
      (pick z.flag (Rename.act s z.u z.fuel x) (Rename.act t z.v z.fuel x))
      (pick z.flag (Rename.act t z.v z.fuel x) (Rename.act s z.u z.fuel x))) :=
  ordered z.flag (Align.coord tail h.head h.du h.dv x)

def roomChange {x y m k i j : Term n} (h : Compare.Room Δ x y m k i j a b)
    (p : Proof Δ (.eq a l)) (u : Proof Δ (.eq b r)) :
    Compare.Room Δ x y m k i j l r :=
  ⟨h.toPosition,replaceBound (.refl _) (mapTwo .pairCode p u) h.fit⟩

def validChange {x y m k i j : Term n} (p : Proof Δ (.eq a l)) (u : Proof Δ (.eq b r))
    (h : Proof Δ (Compare.valid q x y m k i j l r)) :
    Proof Δ (Compare.valid q x y m k i j a b) := by
  have e := mapTwo (paramCourse Compare.step) (mapTwo .pairCode (mapTwo .pairCode p u) (.refl k))
    (Proof.refl (Compare.key x y m))
  have c := mapTwo .nodeCode (Proof.refl (Compare.same i j))
    (mapTwo .nodeCode (mapOne (Source.render templates) p)
      (mapTwo .nodeCode (mapTwo .nodeCode (.refl (.numeral 8)) (mapOne (Source.render templates) u))
        (.refl .zero)))
  exact Close.rawMove e c h

def atom (paths : Orient.Rules q) (tail : Align.Tail s t) (rel : Source.Clause.Rel)
    (h : Info Δ s t z (joinCode (Orient.tag rel) a b)) :
    Proof Δ (goal q s t z (joinCode (Orient.tag rel) a b)) := by
  have lt : Orient.tag rel < 2 := by cases rel <;> decide
  have f := Rename.atAtom (Δ := Δ) s _ lt a b z.fuel z.u
  have g := Rename.atAtom (Δ := Δ) t _ lt a b z.fuel z.v
  have p := (mapThree .ifZero (.refl z.flag) f g).eqTrans (pickJoin _ _ _ _ _ _)
  have u := (mapThree .ifZero (.refl z.flag) g f).eqTrans (pickJoin _ _ _ _ _ _)
  exact validChange p u (Compare.atomStep paths rel (roomChange h.room p u)
    (coord tail h a) (coord tail h b))

end TreeScan.Match
end TimeTravelZF.Aux.Replay.Numeric.Internal
