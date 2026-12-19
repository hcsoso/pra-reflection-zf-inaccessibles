import TimeTravelZF.BoundaryTIOracleScope
set_option autoImplicit false
namespace TimeTravelZF.Inaccessible.Induction.Answers
open Arithmetic Arithmetic.Program PRLogic PRA
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
variable {n m : Nat} {Δ : List (Formula n)} {xs : List (Term n)}
variable {A B : Signed.Formula} {q r : Term n}

open TreeScan.Travel (fst snd)
open TreeScan.Travel
variable {s : Bool} {x y z : Term n}


def vector : Nat → Term n → List (Term n)
  | 0, _ => []
  | m+1, x => fst x :: vector m (snd x)

def pack : List (Term n) → Term n
  | [] => .zero
  | t::ts => TreeScan.Travel.pair t (pack ts)

theorem substVector (σ : Fin n → Term m) (d : Nat) (x : Term n) :
    (vector d x).map (Term.subst σ) = vector d (x.subst σ) := by
  induction d generalizing x <;> simp [vector,fst,snd, *]

theorem vectorSame (x : Term n) {j k : Nat} (hj : A.arity ≤ j) (hk : A.arity ≤ k) :
    holds (vector j x) s A = holds (vector k x) s A := by
  apply scope
  intro i hi
  have aux (i j k : Nat) (x : Term n) (a : i < j) (b : i < k) :
      (vector j x).getD i .zero = (vector k x).getD i .zero := by
    induction i generalizing j k x with
    | zero => cases j <;> cases k <;> first | rfl | omega
    | succ i ih =>
      cases j <;> cases k <;> try omega
      exact ih _ _ _ (by omega) (by omega)
  exact aux i _ _ _ (by omega) (by omega)

def rewriteHead (prefix₀ : List (Term n)) (tail : List (Term n)) (eq : Proof Δ (.eq x y))
    (old : Proof Δ (holds (prefix₀ ++ x :: tail) s A)) :
    Proof Δ (holds (prefix₀ ++ y :: tail) s A) := by
  let F := holds (prefix₀.map rise ++ .var 0 :: tail.map rise) s A
  have openAt (t : Term n) : F.instantiate t = holds (prefix₀ ++ t :: tail) s A := by
    simp only [F,Formula.instantiate,substHolds,List.map_append,List.map_cons,List.map_map,
      Function.comp_def,dropRise,Term.subst,Fin.cases_zero]
    simp
  rw [← openAt x] at old
  rw [← openAt y]
  exact .replace F eq old

def rewriteTail (pre : List (Term n)) (d : Nat) (eq : Proof Δ (.eq x y))
    (old : Proof Δ (holds (pre ++ vector d x) s A)) :
    Proof Δ (holds (pre ++ vector d y) s A) := by
  let F := holds (pre.map rise ++ vector d (.var 0)) s A
  have openAt (t : Term n) : F.instantiate t = holds (pre ++ vector d t) s A := by
    simp only [F,Formula.instantiate,substHolds,List.map_append,substVector,List.map_map,
      Function.comp_def,dropRise,Term.subst,Fin.cases_zero]
    simp
  rw [← openAt x] at old
  rw [← openAt y]
  exact .replace F eq old

end TimeTravelZF.Inaccessible.Induction.Answers
