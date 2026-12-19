import TimeTravelZF.BoundaryTIOracleVector
set_option autoImplicit false
namespace TimeTravelZF.Inaccessible.Induction.Answers
open Arithmetic Arithmetic.Program PRLogic PRA
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
variable {n m : Nat} {Δ : List (Formula n)} {xs : List (Term n)}
variable {A B : Signed.Formula} {q r : Term n}

open TreeScan.Travel (fst snd)
open TreeScan.Travel
variable {s : Bool} {x y z : Term n}

variable {key : Term n} {k i j : Nat}

def put (pre : List (Term n)) (u : Term n) (d : Nat)
    (old : Proof Δ (holds (pre ++ x :: vector d u) s A)) :
    Proof Δ (holds (pre ++ vector (d+1) (TreeScan.Travel.pair x u)) s A) := by
  have t := rewriteTail (pre ++ [x]) d (pairFields.right x u).symmEq
    (s := s) (A := A) (by simpa using old)
  exact rewriteHead pre _ (pairFields.left x u).symmEq (by simpa [snd,TreeScan.Travel.pair] using t)

def putAll (pre xs : List (Term n)) (old : Proof Δ (holds (pre ++ xs) s A)) :
    Proof Δ (holds (pre ++ vector xs.length (pack xs)) s A) := by
  cases xs with
  | nil => exact old
  | cons x xs =>
    have ih := putAll (pre ++ [x]) xs (by simpa using old)
    exact put pre (pack xs) _ (by simpa using ih)
termination_by structural xs

def width (A : Signed.Formula) := (table A).foldr (fun e b => max e.body.arity b) 0

theorem enough {e : Entry} (h : e ∈ table A) : e.body.arity ≤ width A := by
  unfold width
  generalize table A = es at *
  induction es with
  | nil => cases h
  | cons a es ih =>
    rw [List.foldr_cons]
    rcases List.mem_cons.mp h with rfl | h
    · exact Nat.le_max_left _ _
    · exact Nat.le_trans (ih h) (Nat.le_max_right _ _)

def oracle (A : Signed.Formula) (key x : Term n) := truth A key (vector (width A) x)

def start (scope : A.arity ≤ xs.length) (no : Proof Δ (NumberTerms.formula xs A).neg) :
    Proof Δ (oracle A .one (pack xs)) := by
  have data := putAll [] xs (s := false) (A := A) no
  rw [List.nil_append,vectorSame (pack xs) scope (enough (root A false))] at data
  exact negativeRoot data

def pushChild (loc : (table A)[j]? = some ⟨s,B⟩)
    (h : Proof Δ (holds (y :: vector (width A) x) s B)) :
    Proof Δ (oracle A (.numeral j) (TreeScan.Travel.pair y x)) := by
  have bound : B.arity ≤ width A := enough (List.mem_of_getElem? loc)
  have row := put [] x (width A) (x := y) (s := s) (A := B) h
  rw [List.nil_append,vectorSame _ (Nat.le_succ_of_le bound) bound] at row
  exact inject loc row

end TimeTravelZF.Inaccessible.Induction.Answers
