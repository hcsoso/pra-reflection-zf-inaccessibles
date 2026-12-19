import TimeTravelZF.BoundaryTISpecializeGate
set_option autoImplicit false
namespace TimeTravelZF.Inaccessible.Induction.Transfer.Specialize
open Arithmetic Arithmetic.Program PRLogic PRA
open Aux Aux.Replay.Numeric Aux.Replay.Numeric.Internal Script.Scan TreeScan Lowering
open TreeScan.Library TreeScan.Library.Partial
variable {n : Nat} {Δ : List (Formula n)}
open Inaccessible.Deduction.Permanent.Merge.Reserve.History (numberSubst)
open TreeScan.Travel.Inputs
open Source.Quote (form)
open Library.Encode (val)
open NumericBridge (frameOf)
open Source.Quote (num)
open Literal (numeral protect)
variable {w g : Term n}

open TreeScan.Travel.Agreement
variable {q : Program 3} {x i d r : Term n} {xs : List (Term n)} {k l : Nat}

def rule (A : Signed.Formula) (k l : Nat) := (gateCode A k l).apply₂ current contextP

def ruleEq (A : Signed.Formula) (k l : Nat) (x a b : Term n) (h : Proof Δ (.eq (ctx x) g)) :
    Proof Δ (.eq (.ternary (rule A k l) x a b) (.binary (gateCode A k l) x g)) :=
  binaryComp _ _ _ (input x a b) (currentEq x a b) ((readCtx (currentEq x a b)).eqTrans h)

def inspect (A : Signed.Formula) (h : Proof Δ (enabled (rule A k l) q x g)) :
    Proof Δ (accepts A k l x g) :=
  (detect A k l x g).take ((ruleEq A k l x _ _ (.conjLeft h)).symmEq.eqTrans (.conjRight h))

def check (A : Signed.Formula) (path : Includes (rule A k l) q)
    (len : 1+l+xs.length = k) (d : Term n)
    (neg : Proof Δ (present g (tagTerm 8 (tagTerm 11 (principal A k l xs)))))
    (pos : Proof Δ (present g (instanceAt A k l xs i))) :
    Proof Δ (Transfer.checked q d (cell A k l xs i g) g) := by
  refine .conjIntro (cellIntro path ?_) (WidthScan.terminal (j := 9) _ _ _ _ _ _
    (by decide) (by decide) (by decide) (by decide) (by decide))
  exact (ruleEq A k l _ _ _ (cellContext _ _ _ _ _)).eqTrans (introduce A k l len neg pos)

def insert (A : Signed.Formula) (k l : Nat) (xs : List (Term n)) (i g r : Term n) :=
  let y := instanceAt A k l xs i
  cutCell y g (cell A k l xs i (push y g)) r

theorem closedSchema (A : Signed.Formula) (ok : A.arity ≤ k) (l : Nat) :
    (schema A k l).obj ≤ 0 := by
  have b : (body A k).Fits (0+(k+1)) k := by
    rw [Nat.zero_add]
    exact Matrix.rowsFit (Matrix.payloadFit A ok) (Nat.le_succ _) (Nat.le_refl _)
  have c := (Matrix.objectsFit b).1
  induction l with
  | zero => exact c
  | succ l ih => exact ih

def applyAt (A : Signed.Formula) (ok : A.arity ≤ k) (path : Includes (rule A k l) q)
    (cut : Includes cutRule q) (len : 1+l+xs.length = k)
    (neg : Proof Δ (present g (tagTerm 8 (tagTerm 11 (principal A k l xs)))))
    (child : Proof Δ (Transfer.checked q d r (deniedCtx (instanceAt A k l xs i) g))) :
    Proof Δ (Transfer.checked q d (insert A k l xs i g r) g) := by
  have a := check A path len d (presentTail (instanceAt A k l xs i) neg) (presentHead _ _ (Δ := Δ))
  have fit := width (Δ := Δ) (i::xs) (schema A k l) (closedSchema A ok l)
    (d := d) (fitOfGap (zeroAdd _))
  exact .conjIntro (TreeScan.cut cut (.conjLeft a) (.conjLeft child))
    (WidthScan.cut fit (.conjRight a) (.conjRight child))


end TimeTravelZF.Inaccessible.Induction.Transfer.Specialize
