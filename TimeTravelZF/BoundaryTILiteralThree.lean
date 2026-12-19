import TimeTravelZF.BoundaryTILiteralObject
set_option autoImplicit false
namespace TimeTravelZF.Inaccessible.Induction.Transfer.Literal
open Arithmetic Arithmetic.Program PRLogic PRA
open Aux Aux.Replay.Numeric Aux.Replay.Numeric.Internal Script.Scan TreeScan Lowering
open TreeScan.Library TreeScan.Library.Partial
variable {n : Nat} {Δ : List (Formula n)}
open Inaccessible.Deduction.Permanent.Merge.Reserve.History (numberSubst)
open TreeScan.Travel.Inputs
open Source.Quote (form)
open Library.Encode (val)

open TreeScan.Travel.Agreement
variable {q : Program 3} {i g d a b c : Term n} {o : Nat}

def three (a b c g : Term n) :=
  let ab := joinCode 9 a b
  cutCell ab g (TreeScan.terminal ab c (push ab g)) (TreeScan.terminal a b (deniedCtx ab g))

def terminalCheck (path : Includes splitRule q) (d : Term n)
    (l : Proof Δ (present g a)) (r : Proof Δ (present g b))
    (no : Proof Δ (present g (tagTerm 8 (joinCode 9 a b)))) :
    Proof Δ (Transfer.checked q d (TreeScan.terminal a b g) g) :=
  .conjIntro (terminalIntro path l r no) (WidthScan.terminal (j := 4) _ _ _ _ _ _
    (by decide) (by decide) (by decide) (by decide) (by decide))

def threeCheck (cut : Includes cutRule q) (split : Includes splitRule q)
    (fit : Proof Δ (ObjectWalk.DiagonalRead.accepts d (joinCode 9 a b)))
    (l : Proof Δ (present g a)) (r : Proof Δ (present g b)) (s : Proof Δ (present g c))
    (no : Proof Δ (present g (tagTerm 8 (joinCode 9 (joinCode 9 a b) c)))) :
    Proof Δ (Transfer.checked q d (three a b c g) g) := by
  let ab := joinCode 9 a b
  have p := terminalCheck split d (presentHead ab g) (presentTail ab s) (presentTail ab no)
  have t := terminalCheck split d (presentTail (tagTerm 8 ab) l)
    (presentTail (tagTerm 8 ab) r) (presentHead (tagTerm 8 ab) g)
  exact .conjIntro (TreeScan.cut cut (.conjLeft p) (.conjLeft t))
    (WidthScan.cut fit (.conjRight p) (.conjRight t))

def twoObjects (B : F) (x y : Nat) (i g r : Term n) :=
  let a := formula i 0 (B.ex.inst x)
  objectCell B.ex x i g (objectCell (B.rename (ZF.up (ZF.push x id))) y i (deniedCtx a g) r)

def pairCtx (B : F) (x y : Nat) (i g : Term n) :=
  objectContext (B.rename (ZF.up (ZF.push x id))) y i (objectContext B.ex x i g)

def openBoth (B : F) (x y : Nat) (rules : ObjectRules q)
    (hx : x < o) (hy : y < o) (fx : (B.ex.inst x).obj ≤ o)
    (fy : ((B.rename (ZF.up (ZF.push x id))).inst y).obj ≤ o)
    (bound : Proof Δ (Internal.lower d (.numeral o)))
    (neg : Proof Δ (present g (Inst.denied (formula i 0 B.ex))))
    {r : Term n} (next : Proof Δ (Transfer.checked q d r (pairCtx B x y i g))) :
    Proof Δ (Transfer.checked q d (twoObjects B x y i g r) g) := by
  refine object B.ex rules hx fx bound neg ?_
  refine object (B.rename (ZF.up (ZF.push x id))) rules hy fy bound ?_ next
  rw [F.inst,F.rename,formula]
  exact presentHead _ _

end TimeTravelZF.Inaccessible.Induction.Transfer.Literal
