import TimeTravelZF.BoundaryTISpecializeShift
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
open Literal (ObjectRules)
variable {q : Program 3} {xs : List (Term n)} {d : Term n} {o : Nat}

def refutation (B : F) (xs : List (Term n)) : Nat → Term n → Term n
  | 0, g => clashCell (formula xs 0 B) g
  | k+1, g => objectCell (inside B k) k xs g
      (refutation B xs k (objectContext (inside B k) k xs g))

def checkObjects {g : Term n} (B : F) (rules : ObjectRules q) (h : B.obj ≤ o)
    (bound : Proof Δ (Internal.lower d (.numeral o))) (k : Nat) (le : k ≤ o)
    (pos : Proof Δ (present g (formula xs 0 B)))
    (neg : Proof Δ (present g (tagTerm 8 (formula xs 0 (stage B k))))) :
    Proof Δ (Transfer.checked q d (refutation B xs k g) g) := by
  match k with
  | 0 =>
    rw [finish] at neg
    exact .conjIntro (TreeScan.clash rules.clash pos neg)
      (WidthScan.terminal (j := 0) _ _ _ _ _ _ (by decide) (by decide) (by decide)
        (by decide) (by decide))
  | k+1 =>
    have lt : k ≤ o := Nat.le_trans (Nat.le_succ k) le
    refine object (inside B k) (x := k) (xs := xs) rules le ?_ bound neg ?_
    · rw [step]
      exact boundStage B h lt
    · refine checkObjects B rules h bound k lt (presentTail _ pos) ?_
      unfold objectContext
      rw [step]
      exact presentHead _ _
termination_by structural k

def body (A : Signed.Formula) (k : Nat) := Matrix.rows k (Matrix.payload A k)

theorem bodyBound (A : Signed.Formula) {k : Nat} (ok : A.arity ≤ k) :
    (body A k).obj ≤ k+1 :=
  (Matrix.rowsFit (Matrix.payloadFit A ok) (Nat.le_succ k) (Nat.le_refl k)).1

def refute (A : Signed.Formula) (ok : A.arity ≤ xs.length) (rules : ObjectRules q)
    (bound : Proof Δ (Internal.lower d (.numeral (xs.length+1))))
    (pos : Proof Δ (present g (Assemble.goal A xs (denial A xs))))
    (neg : Proof Δ (present g (tagTerm 8 (formula xs 0
      (Matrix.objects (xs.length+1) (body A xs.length)))))) :
    Proof Δ (Transfer.checked q d (refutation (body A xs.length) xs (xs.length+1) g) g) := by
  refine checkObjects _ rules (bodyBound A ok) bound _ (Nat.le_refl _) (Literal.member (goal A xs) pos) ?_
  rw [start _ (bodyBound A ok)]
  exact neg


end TimeTravelZF.Inaccessible.Induction.Transfer.Specialize
