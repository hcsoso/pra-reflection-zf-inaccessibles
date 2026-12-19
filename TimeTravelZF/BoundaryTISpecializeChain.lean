import TimeTravelZF.BoundaryTISpecializeRule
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
variable {q : Program 3} {d : Term n} {k : Nat}

def menu (A : Signed.Formula) (k : Nat) (q : Program 3) : Nat → Program 3
  | 0 => q
  | l+1 => eitherP (rule A k l) (menu A k q l)

def path (A : Signed.Formula) (k : Nat) (q : Program 3) (l j : Nat) (lt : j < l) :
    Includes (rule A k j) (menu A k q l) := by
  match l with
  | 0 => omega
  | l+1 =>
    by_cases e : j = l
    · subst j
      exact .first .here
    · exact .second (path A k q l j (by omega))
termination_by structural l

def chain (A : Signed.Formula) (k : Nat) :
    List (Term n) → List (Term n) → Term n → Term n
  | [], xs, g => refutation (body A k) xs (k+1) g
  | i::todo, xs, g =>
    insert A k todo.length xs i g
      (chain A k todo (i::xs) (deniedCtx (instanceAt A k todo.length xs i) g))

def chainCheck {g : Term n} (A : Signed.Formula) (full : List (Term n))
    (ok : A.arity ≤ full.length) (rules : Literal.ObjectRules q)
    (paths : ∀ j < full.length, Includes (rule A full.length j) q)
    (room : Proof Δ (Internal.lower d (.numeral (full.length+1))))
    (todo xs : List (Term n)) (eq : todo.reverse ++ xs = full)
    (pos : Proof Δ (present g (Assemble.goal A full (denial A full))))
    (neg : Proof Δ (present g (tagTerm 8 (formula xs 0 (schema A full.length todo.length))))) :
    Proof Δ (Transfer.checked q d (chain A full.length todo xs g) g) := by
  match todo with
  | [] =>
    change xs = full at eq
    subst xs
    exact refute A ok rules room pos neg
  | i::todo =>
    have len := congrArg List.length eq
    simp only [List.length_append,List.length_reverse,List.length_cons] at len
    refine applyAt A ok (paths todo.length (by omega)) rules.cut (xs := xs) (i := i)
      (by omega) neg ?_
    refine chainCheck A full ok rules paths room todo (i::xs) ?_
      (presentTail _ pos) (presentHead _ _)
    simpa only [List.reverse_cons,List.append_assoc,List.singleton_append] using eq
termination_by structural todo


end TimeTravelZF.Inaccessible.Induction.Transfer.Specialize
