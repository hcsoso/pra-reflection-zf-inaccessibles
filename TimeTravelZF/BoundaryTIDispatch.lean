import TimeTravelZF.BoundaryTIPacket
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
variable {T : Signed.Formula} {i : Nat}

def plan {u f x c w : Term n} {σ : Nat → Num} {xs : List (Term n)} {i : Nat}
    (A : Signed.Formula) (pos : Position T i A) (scope : A.arity ≤ xs.length)
    (t : Checked Δ N p s log u f x c w σ A)
    (old : Proof Δ (Stored.valid (Stored.fact T) g)) :
    Proof Δ (.imp (frontier xs x A) (offer T N p s log g u f x c w σ xs i A)) := by
  match A with
  | .atom _ => exact .impIntro (.logical (.premise .zero))
  | .neg B =>
    exact .impIntro (.conjIntro (PRA.under _ t.callback)
      (supply pos.neg scope (PRA.under _ old) (.logical (.premise .zero))))
  | .conj B C =>
    simp only [Signed.Formula.arity,Nat.max_le] at scope
    exact alternative (plan B pos.left scope.1 t.both.1 old) (plan C pos.right scope.2 t.both.2 old)
  | .ex B =>
    exact plan B (xs := lhs x :: xs) pos.ex (by
      simp only [Signed.Formula.arity,List.length_cons] at *; omega) t.child old
termination_by structural A

/-- The service index and tuple are retrieved from the saved list.
The caller, the numerical link and the new validated facts are returned
together on the very same branch of the certificate. -/
def dispatch (pos : Position T i A)
    (t : Checked Δ N p s log u f x c w σ A)
    (h : Matches Δ w σ (vector (width T) a) A.arity)
    (old : Proof Δ (Stored.valid (Stored.fact T) g))
    (hit : Proof Δ (mem g (Travel.pair (.numeral (i+1)) a))) :
    Proof Δ (offer T N p s log g u f x c w σ (vector (width T) a) i A) := by
  have no := project (Witness.PositionNegative pos) (Stored.retrieve old hit)
  have bound : A.arity ≤ width T := enough (List.mem_of_getElem? pos.positive)
  have len (j : Nat) (v : Term n) : (vector j v).length = j := by
    induction j generalizing v <;> simp [vector, *]
  exact .impElim (plan A pos (by rw [len]; exact bound) t old) (locate t h no)

end TimeTravelZF.Inaccessible.Induction.NumericBridge
