import TimeTravelZF.TotalCall
import TimeTravelZF.OrientSelect

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}


namespace TreeScan.Travel
open Script.Scan Arithmetic.Program.Batch
variable {s N x z y t j a b c d u v w : Term n}
variable {xs : Fin 3 → Term n} {p q r : Program 3}

def fst (a : Term n) := Term.unary .leftCode a
def snd (a : Term n) := Term.unary .rightCode a
def pair (a b : Term n) := Term.binary .pairCode a b
def fields (x z y t j : Term n) := pair x (pair z (pair y (pair t j)))
def dots (s : Term n) := fst (snd s)
def graph (s : Term n) := fst (fst (snd (snd s)))
def stamp (a : Term n) := fst (snd a)
def credit (a : Term n) := fst (snd (snd a))
def history (a : Term n) := snd (snd (snd a))
def slot (ds i a : Term n) := Formula.eq (.binary Lists.lookup ds i) (.unary .succ a)
def companion (x a b : Term n) := Formula.eq (.ternary Lists.companionTest x a b) .one
def same (s w x : Term n) := Formula.eq (.binary Lists.member (graph s) (pair w x)) .one
def result (s a d u v j z : Term n) :=
  pair (fst s) (.ternary Trip.pasteBoard u (snd s) (fields a d v j z))

/-- The seven reads must return entries. In particular an out-of-range
history read cannot be used as evidence for the coordinate zero. -/
structure Guards (Δ : List (Formula n)) (N s x z y t j a b c d u v w : Term n) where
  key : Proof Δ (slot (dots s) x a)
  upper : Proof Δ (slot (dots s) z b)
  first : Proof Δ (slot (dots s) y c)
  mark : Proof Δ (slot (dots s) t d)
  left : Proof Δ (companion x a b)
  roof : Proof Δ (.eq (fst c) .one)
  right : Proof Δ (companion y c d)
  past : Proof Δ (slot (fst s) (stamp d) u)
  pivot : Proof Δ (slot (fst u) j v)
  image : Proof Δ (slot (history d) j w)
  paid : Proof Δ (nonzeroTerm (credit a))
  full : Proof Δ (.eq (credit v) N)
  identified : Proof Δ (same s w x)

def Require (q k : Program 3) := ifZero.apply₃ q (constNat 3 0) k

def acceptRead (e : Proof Δ (.eq (.app p xs) (.unary .succ a)))
    (h : Proof Δ (.eq (.app q xs) b)) :
    Proof Δ (.eq (.app (Require p q) xs) b) := takeSucc _ _ _ xs e h

def value (e : Proof Δ (.eq (.app p xs) (.unary .succ a))) :
    Proof Δ (.eq (.app (pred.apply₁ p) xs) a) :=
  (unaryComp .pred _ xs e).eqTrans (predSucc _)

def join (e : Proof Δ (.eq (.app p xs) .one)) (f : Proof Δ (.eq (.app q xs) .one)) :
    Proof Δ (.eq (.app (andP p q) xs) .one) := Orient.selectYes e f

def equal (e : Proof Δ (.eq (.app p xs) a)) (f : Proof Δ (.eq (.app q xs) a)) :
    Proof Δ (.eq (.app (equalP p q) xs) .one) :=
  takeZero _ _ _ xs ((binaryComp .sub _ _ xs f e).eqTrans (diffSelf a))
    (takeZero _ _ _ xs ((binaryComp .sub _ _ xs e f).eqTrans (diffSelf a)) (oneEq xs))

def positive (e : Proof Δ (.eq (.app p xs) a)) (h : Proof Δ (nonzeroTerm a)) :
    Proof Δ (.eq (.app (ifLt (constNat 3 0) p (constNat 3 1) (constNat 3 0)) xs) .one) :=
  takeSucc _ _ _ xs (((binaryComp .sub _ _ xs e (numeralEquation xs 0)).eqTrans
    (subZero a)).eqTrans (.impElim (zeroCases a) h)) (oneEq xs)

def firstField (e : Proof Δ (.eq (.app p xs) (pair a b))) :
    Proof Δ (.eq (.app (leftCode.apply₁ p) xs) a) :=
  (unaryComp .leftCode _ xs e).eqTrans (pairFields.left _ _)

def secondField (e : Proof Δ (.eq (.app p xs) (pair a b))) :
    Proof Δ (.eq (.app (rightCode.apply₁ p) xs) b) :=
  (unaryComp .rightCode _ xs e).eqTrans (pairFields.right _ _)

def credential (e : Proof Δ (.eq (.app p xs) a)) :
    Proof Δ (.eq (.app (leftCode.apply₁ (rightCode.apply₁ (rightCode.apply₁ p))) xs) (credit a)) :=
  unaryComp .leftCode _ xs (unaryComp .rightCode _ xs (unaryComp .rightCode _ xs e))

end TreeScan.Travel

end TimeTravelZF.Aux.Replay.Numeric.Internal
