import TimeTravelZF.BookPaths

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}


namespace TreeScan.Library
open Script.Scan Lowering
variable {x g l r : Term n} {R : Formula n}
def matchP (e : Key) := gate current (location e) (constNat 3 1)
def lookup : List Key → Program 3
  | [] => .zero 3
  | e :: es => eitherP (matchP e) (lookup es)

def hit (e : Key) (l r : Term n) (eq : Proof Δ (.eq x (address e))) :
    Proof Δ (.eq (.ternary (matchP e) x l r) .one) :=
  gateIntro (currentEq x l r) (locationEq e (input x l r)) eq (oneEq _)

def intro (es : List Key) (e : Key) (l r : Term n) (mem : e ∈ es)
    (eq : Proof Δ (.eq x (address e))) : Proof Δ (.eq (.ternary (lookup es) x l r) .one) := by
  match es with
  | [] => exact False.elim (List.not_mem_nil mem)
  | a :: es =>
    refine (branchEq _ _ _ _ _).eqTrans ?_
    if same : e = a then
      subst a
      exact firstChoice _ (hit e l r eq)
    else
      exact secondChoice _ (intro es e l r ((List.mem_cons.mp mem).resolve_left same) eq)
termination_by structural es

def elim {Δ : List (Formula n)} (es : List Key) (ok : Proof Δ (.eq (.ternary (lookup es) x l r) .one))
    (step : ∀ e ∈ es, Proof Δ (.imp (.eq x (address e)) R)) : Proof Δ R := by
  match es with
  | [] => exact .absurd (.impElim (.succNotZero .zero) (ok.symmEq.eqTrans (.equation (.zero _))))
  | e :: es =>
    refine chooseCases ((branchEq (matchP e) (lookup es) x l r).symmEq.eqTrans ok) ?_ ?_
    · refine .impIntro (.impElim (PRA.under _ (step e (List.mem_cons_self ..))) ?_)
      exact .conjLeft (gateElim (c := constNat 3 1) (currentEq x l r)
        (locationEq e (input x l r)) assumeEq)
    · exact .impIntro (elim es assumeEq (fun a ha =>
        PRA.under _ (step a (List.mem_cons_of_mem e ha))))
termination_by structural es
end TreeScan.Library

end TimeTravelZF.Aux.Replay.Numeric.Internal
