import TimeTravelZF.BoundaryTIProduce
set_option autoImplicit false
namespace TimeTravelZF.Inaccessible.Induction.Witness
open Arithmetic Arithmetic.Program PRLogic PRA
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal TreeScan.Travel
variable {n m : Nat} {Δ : List (Formula n)} {xs : List (Term n)}
  {x y z a b : Term n} {A B : Signed.Formula}

open NumericBridge Answers TreeScan
variable {i : Nat} {T : Signed.Formula} {g : Term n}

/-- Occurrences are indexed in the full conclusion. Each new negative
leaf contributes just its body index and its current parameter tuple. -/
def batch (xs : List (Term n)) (z : Term n) (i : Nat) (g : Term n) : Signed.Formula → Term n
  | .atom _ => g
  | .neg _ => push (Travel.pair (.numeral (i+3)) (Answers.pack xs)) g
  | .conj A B => batch xs (snd z) (i+2+(table A).length) (batch xs (fst z) (i+2) g A) B
  | .ex A => batch (fst z :: xs) (snd z) (i+2) g A

theorem PositionNegative (pos : Position T i A) : (table T)[i+1]? = some ⟨false,A⟩ :=
  pos (j := 1) (by rw [Answers.table.eq_def]; rfl)

def deny (pos : Position T i A) (scope : A.arity ≤ xs.length)
    (no : Proof Δ (NumberTerms.formula xs A).neg) :
    Proof Δ (oracle T (.numeral (i+1)) (Answers.pack xs)) := by
  have data := putAll [] xs (s := false) (A := A) no
  have bound : A.arity ≤ width T := enough (List.mem_of_getElem? (PositionNegative pos))
  rw [List.nil_append,vectorSame (Answers.pack xs) scope bound] at data
  exact inject (PositionNegative pos) data

def register {xs : List (Term n)} {z g : Term n} {i : Nat} (A : Signed.Formula)
    (pos : Position T i A) (scope : A.arity ≤ xs.length) (ok : Proof Δ (supports xs z A))
    (old : Proof Δ (Stored.valid (Stored.fact T) g)) :
    Proof Δ (Stored.valid (Stored.fact T) (batch xs z i g A)) := by
  match A with
  | .atom _ => exact old
  | .neg B => exact Stored.add (deny pos.neg scope ok) old
  | .conj B C =>
    simp only [Signed.Formula.arity,Nat.max_le] at scope
    have l := register B (z := fst z) pos.left scope.1 (.conjLeft ok) old
    exact register C (z := snd z) pos.right scope.2 (.conjRight ok) l
  | .ex B =>
    exact register B (z := snd z) (xs := fst z :: xs) pos.ex (by
      simp only [Signed.Formula.arity,List.length_cons] at *; omega) ok old
termination_by structural A

end TimeTravelZF.Inaccessible.Induction.Witness
