import TimeTravelZF.BoundaryTIDispatch
set_option autoImplicit false
namespace TimeTravelZF.Inaccessible.Induction.NumericBridge
open Arithmetic Arithmetic.Program PRLogic PRA Aux
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal TreeScan Library Library.Encode Source.Quote
open TreeScan.Travel.Agreement.ProofTree.Depth
variable {n : Nat} {Δ : List (Formula n)} {w x y : Term n}
  {xs : List (Term n)} {σ : Nat → Num} {d : Nat} {D : Signed.Atom}
open TreeScan.Travel TreeScan.Travel.Agreement Script.Scan Lowering
open Inputs.Archive.Links.Cert.Vault.Correspondence (agreement)
variable {N p s log f g c u a b : Term n} {A B : Signed.Formula}
open Inputs.Archive Inputs.Archive.Links

open Answers

def frameOf (w : Term n) : List (Term n) → Term n
  | [] => w
  | x :: xs => Env.extended true (frameOf w xs) x

def values (w : Term n) (xs : List (Term n)) :
    Matches Δ (frameOf w xs) Signed.Term.var xs xs.length := by
  match xs with
  | [] => intro i hi; exact False.elim (Nat.not_lt_zero _ hi)
  | a :: xs =>
    intro i hi
    cases i with
    | zero => exact Eval.readHead (frameOf w xs) a
    | succ i =>
      exact (Eval.readNext (frameOf w xs) a i).eqTrans (values w xs i (Nat.lt_of_succ_lt_succ hi))
termination_by structural xs

def projection (xs : List (Term n)) {j d : Nat} (inScope : j < xs.length) (fits : j < d) :
    Proof Δ (.eq (xs.getD j .zero) ((vector d (pack xs)).getD j .zero)) := by
  match xs, j, d with
  | [], _, _ => exact False.elim (Nat.not_lt_zero _ inScope)
  | _, _, 0 => exact False.elim (Nat.not_lt_zero _ fits)
  | a :: xs, 0, d+1 => exact (pairFields.left a (pack xs)).symmEq
  | a :: xs, j+1, d+1 =>
    have tail := projection xs (Nat.lt_of_succ_lt_succ inScope) (Nat.lt_of_succ_lt_succ fits)
    let t := (vector d (.var (n := n+1) 0)).getD j .zero
    have eq (v : Term n) : t.subst (Fin.cases v Term.var) = (vector d v).getD j .zero := by
      have h := substVector (Fin.cases v Term.var) d (.var 0)
      change _ = vector d v at h
      rw [← h]
      unfold t List.getD
      rw [List.getElem?_map]
      cases (vector d (.var (n := n+1) 0))[j]? <;> simp
    let C := Formula.eq (rise (xs.getD j .zero)) t
    have inst (v : Term n) : C.instantiate v = .eq (xs.getD j .zero) ((vector d v).getD j .zero) := by
      rw [Formula.instantiate,Formula.subst,dropRise,eq]
    rw [← inst] at tail
    change Proof Δ (.eq (xs.getD j .zero) ((vector d (snd (Travel.pair a (pack xs)))).getD j .zero))
    rw [← inst]
    exact .replace C (pairFields.right _ _).symmEq tail
termination_by structural xs

def atTuple (w : Term n) (xs : List (Term n)) (bound : A.arity ≤ xs.length)
    (wide : A.arity ≤ d) :
    Matches Δ (frameOf w xs) Signed.Term.var (vector d (pack xs)) A.arity :=
  fun j lt => (values w xs j (Nat.lt_of_lt_of_le lt bound)).eqTrans
    (projection xs (Nat.lt_of_lt_of_le lt bound) (Nat.lt_of_lt_of_le lt wide))

end TimeTravelZF.Inaccessible.Induction.NumericBridge
