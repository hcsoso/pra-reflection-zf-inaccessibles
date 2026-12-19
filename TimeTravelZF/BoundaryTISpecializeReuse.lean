import TimeTravelZF.BoundaryTISpecializeReplay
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
open Theory (conclusionEnd)
open Theory.Compile.TowerReplay (reuse reuseEq)
open Arithmetic.Stopping
variable {q : Program 3} {xs : List (Term n)} {k : Nat} {p a t : Term n}

def legacy (k : Nat) := reuse (Theory.Compile.TowerReplay.rules k.pred)
def extra (k : Nat) := eitherP (Keep.rule 1) (legacy k)

def admit (k : Nat) (path : Includes (legacy k) q)
    (h : Proof Δ (Denial.input k p a)) :
    Proof Δ (Transfer.checked q .zero (.binary (Denial.compile k) p a)
      (deniedCtx (rendered a) (Denial.context k))) := by
  have parts := recover (Proof.conjLeft h)
  have src := Proof.conjRight parts
  exact .conjIntro (enter ((atLive _ (liveOf src)).eqTrans
    (path.apply ((reuseEq _ _ _ _).eqTrans src))) (.conjLeft parts)) (.conjRight h)

def oldTree (k : Nat) (p a g : Term n) :=
  unaryCell 1 (deniedCtx (rendered a) (Denial.context k)) g (.binary (Denial.compile k) p a)

def weaken (k : Nat) (path : Includes (legacy k) q) (one : Includes (Keep.rule 1) q)
    (two : Includes (Keep.rule 2) q) (t : Term n) (h : Proof Δ (Denial.input k p a)) :
    let g := deniedCtx (rendered a) (push t (Denial.context k))
    Proof Δ (Transfer.checked q .zero (oldTree k p a g) g) := by
  have old := admit k path h
  cases k with
  | zero =>
    exact .conjIntro (Keep.intro one (Keep.cons (m := 0) (presentHead _ _) (.refl _))
      (.conjLeft old)) (WidthScan.keep (.conjRight old))
  | succ j =>
    exact .conjIntro (Keep.intro two (Keep.cons (m := 1) (presentHead _ _)
      (Keep.cons (m := 0) (presentTail _ (presentTail _ (presentHead _ _))) (.refl _)))
      (.conjLeft old)) (WidthScan.keep (.conjRight old))

def tailPath (A : Signed.Formula) (k : Nat) {s : Program 3} (h : Includes s q) (l : Nat) :
    Includes s (menu A k q l) := by
  match l with
  | 0 => exact h
  | l+1 => exact .second (tailPath A k h l)
termination_by structural l

def extraPath (A : Signed.Formula) {m : Nat} (ok : A.arity ≤ m) {s : Program 3}
    (h : Includes s q) : Includes s (Reader.scanner (table q A ok)) :=
  Reader.basePath (.second (.second (.second (.second (tailPath A m h m)))))


end TimeTravelZF.Inaccessible.Induction.Transfer.Specialize
