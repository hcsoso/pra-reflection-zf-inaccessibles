import TimeTravelZF.BookEquation

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}


namespace TreeScan.Library
open Script.Scan Lowering
variable {x g l r : Term n} {R : Formula n}
namespace Partial
open Source.Quote Library.Encode
variable {w a b c d : Term n} {k : Nat} {xs : Fin k → Term n} {p q : Program k}
/-- A constant may still depend on the surrounding PRA parameters.
Only de Bruijn indices below a number binder remain symbolic. -/
inductive E (n : Nat) where
  | lit (v : Term n)
  | bound (i : Nat)
  | next (t : E n)
  | bin (mul : Bool) (l r : E n)

def op (mul : Bool) : Program 2 := if mul then .mul else .add
def key (mul : Bool) : Nat := if mul then 4 else 3
def encode : E n → Term n
  | .lit v => tagTerm 0 v
  | .bound i => tagTerm 1 (.numeral i)
  | .next t => tagTerm 2 (encode t)
  | .bin m t u => joinCode (key m) (encode t) (encode u)

def inc : E n → E n
  | .lit v => .lit (.unary .succ v)
  | t => .next t
def combine (m : Bool) : E n → E n → E n
  | .lit v, .lit w => .lit (.binary (op m) v w)
  | t, u => .bin m t u

def incP (p : Program k) := ifZero.apply₃ (tagP p) (fixed 0 (succ.apply₁ (bodyP p))) (fixed 2 p)
def combineP (m : Bool) (p q : Program k) :=
  let node := fixed (key m) (pairCode.apply₂ p q)
  let computed := fixed 0 ((op m).apply₂ (bodyP p) (bodyP q))
  ifZero.apply₃ (tagP p) (ifZero.apply₃ (tagP q) computed node) node

def literal (h : Proof Δ (.eq (.app p xs) (encode (.lit a)))) :
    Proof Δ (.eq (.app (tagP p) xs) .zero) := (firstEq h).eqTrans (headEq _ _)
def payload (h : Proof Δ (.eq (.app p xs) (encode (.lit a)))) :
    Proof Δ (.eq (.app (bodyP p) xs) a) := (moreEq h).eqTrans (tailEq _ _)

def degree : E n → Nat
  | .lit _ | .bound _ => 0
  | .next _ => 1
  | .bin true .. => 3
  | .bin false .. => 2

def symbolic : E n → Prop
  | .lit _ => False
  | _ => True

def positive {t : E n} (h : Proof Δ (.eq (.app p xs) (encode t))) (ok : symbolic t) :
    Proof Δ (.eq (.app (tagP p) xs) (.unary .succ (.numeral (degree t)))) := by
  cases t with
  | lit => exact False.elim ok
  | bin m _ _ => cases m <;> exact (firstEq h).eqTrans (headEq _ _)
  | _ => exact (firstEq h).eqTrans (headEq _ _)

def incEq {t : E n} (h : Proof Δ (.eq (.app p xs) (encode t))) :
    Proof Δ (.eq (.app (incP p) xs) (encode (inc t))) := by
  cases t
  case lit => exact takeZero _ _ _ xs (literal h) (fixedEq 0 (unaryComp .succ _ xs (payload h)))
  all_goals exact takeSucc _ _ _ xs (positive h trivial) (fixedEq 2 h)

def combineEq (m : Bool) {t u : E n} (h : Proof Δ (.eq (.app p xs) (encode t)))
    (e : Proof Δ (.eq (.app q xs) (encode u))) :
    Proof Δ (.eq (.app (combineP m p q) xs) (encode (combine m t u))) := by
  have node := fixedEq (key m) (binaryComp .pairCode _ _ xs h e)
  cases t
  case lit =>
    refine takeZero _ _ _ xs (literal h) ?_
    cases u
    case lit =>
      exact takeZero _ _ _ xs (literal e) (fixedEq 0 (binaryComp (op m) _ _ xs (payload h) (payload e)))
    all_goals exact takeSucc _ _ _ xs (positive e trivial) node
  all_goals exact takeSucc _ _ _ xs (positive h trivial) node
end Partial
end TreeScan.Library

end TimeTravelZF.Aux.Replay.Numeric.Internal
