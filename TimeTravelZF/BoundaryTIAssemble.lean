import TimeTravelZF.BoundaryTIConstruct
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
open Inputs ProofTree
open Cert (header)
open Track.Batch (baseAt testAt)
variable {z : Term n} {i : Nat}

/-- The occurrence fixes the journal entry. The two terms are the
saved denial and its pointer. No entries are needed for positive atoms. -/
abbrev Directory (n : Nat) := Nat → Term n × Term n

def entries (N p s log : Term n) (dir : Directory n) :
    Term n → (Nat → Num) → Term n → Nat → Signed.Formula → Formula n
  | _, _, _, _, .atom _ => .eq .zero .zero
  | w, σ, _, i, .neg B => filed N p s log w (quoted σ B) (dir (i+3)).1 (dir (i+3)).2
  | w, σ, z, i, .conj B C => .conj (entries N p s log dir w σ (fst z) (i+2) B)
      (entries N p s log dir w σ (snd z) (i+2+(Answers.table B).length) C)
  | w, σ, z, i, .ex B => entries N p s log dir (Env.extended true w (fst z)) (Aux.under σ)
      (snd z) (i+2) B

def assemble {xs : List (Term n)} {w z : Term n} {σ : Nat → Num} {i : Nat}
    (dir : Directory n) (A : Signed.Formula) (h : Matches Δ w σ xs A.arity)
    (ok : Proof Δ (Witness.supports xs z A))
    (rows : Proof Δ (entries N p s log dir w σ z i A)) :
    Built Δ N p s log w (quoted σ A) := by
  match A with
  | .atom d => exact Built.atomic h ok
  | .neg B => exact Built.negative (x := (dir (i+3)).1) (z := (dir (i+3)).2) rows
  | .conj B C =>
    exact Built.join
      (assemble (z := fst z) (i := i+2) dir B (h.restrict (Nat.le_max_left _ _))
        (.conjLeft ok) (.conjLeft rows))
      (assemble (z := snd z) (i := i+2+(Answers.table B).length) dir C
        (h.restrict (Nat.le_max_right _ _)) (.conjRight ok) (.conjRight rows))
  | .ex B =>
    exact Built.number (fst z) (assemble (z := snd z) (i := i+2) dir B
      ((h.extend (fst z)).restrict (by simp only [Signed.Formula.arity]; omega)) ok rows)
termination_by structural A

end TimeTravelZF.Inaccessible.Induction.NumericBridge
