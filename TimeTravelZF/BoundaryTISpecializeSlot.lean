import TimeTravelZF.BoundaryTIAssembleProof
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

def argument (xs : List (Term n)) (d j : Nat) :=
  match xs[j]? with
  | some i => numeral i
  | none => val (num (.var (d + (j-xs.length))))

def plug (xs : List (Term n)) (d j : Nat) :=
  if j < d then val (num (.var j)) else argument xs d (j-d)

def far (w : Term n) (xs : List (Term n)) (j : Nat) (ge : xs.length ≤ j) :
    Proof Δ (.eq (Eval.frame (frameOf w xs) j) (Eval.frame w (j-xs.length))) := by
  match xs, j with
  | [], j => exact .refl _
  | _ :: _, 0 => simp at ge
  | i :: xs, j+1 =>
    rw [List.length_cons,Nat.succ_sub_succ_eq_sub]
    exact (Eval.readNext _ _ _).eqTrans (far w xs j (Nat.le_of_succ_le_succ ge))
termination_by structural xs

def near (w : Term n) (xs : List (Term n)) (j : Nat) {x : Term n} (eq : xs[j]? = some x) :
    Proof Δ (.eq (Eval.frame (frameOf w xs) j) x) := by
  match xs, j with
  | [], _ => simp at eq
  | i :: xs, 0 =>
    have e : i = x := Option.some.inj eq
    subst x
    exact Eval.readHead _ _
  | i :: xs, j+1 => exact (Eval.readNext _ _ _).eqTrans (near w xs j eq)
termination_by structural xs

def openSlot (xs : List (Term n)) (d j : Nat) (w : Term n) :
    Proof Δ (.eq (project d w (argument xs d j)) (tagTerm 0 (Eval.frame (frameOf w xs) j))) := by
  unfold argument
  split
  · rename_i i eq
    exact (protect d i w).eqTrans (mapTwo .nodeCode (.refl _) (near w xs j eq).symmEq)
  · rename_i eq
    have le : xs.length ≤ j := List.getElem?_eq_none_iff.mp eq
    have h := closeEq (Δ := Δ) d (Env.nums w) (.var (d+(j-xs.length)))
    simp only [Partial.read,atDepth,show ¬ d+(j-xs.length) < d by omega,ite_false,
      Nat.add_sub_cancel_left] at h
    exact h.eqTrans (mapTwo .nodeCode (.refl _) (far w xs j le).symmEq)

def slot (xs : List (Term n)) (d : Nat) (w : Term n) (j : Nat) :
    Proof Δ (.eq (project d w (plug xs d j))
      (encode (atDepth d (Env.nums (frameOf w xs)) j))) := by
  by_cases lt : j < d
  · rw [plug,ite_eq_left lt]
    have e := closeEq (Δ := Δ) d (Env.nums w) (.var j)
    simp only [Partial.read,atDepth,lt,ite_true] at e ⊢
    exact e
  rw [plug,ite_eq_right lt,atDepth,ite_eq_right lt]
  exact openSlot xs d (j-d) w

end TimeTravelZF.Inaccessible.Induction.Transfer.Specialize
