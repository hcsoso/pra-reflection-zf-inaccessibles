import TimeTravelZF.BoundaryTIEmit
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

def emitProof {xs : List (Term n)} {w z : Term n} {σ : Nat → Num} {i : Nat}
    (dir : Directory n) (A : Signed.Formula) (h : Matches Δ w σ xs A.arity)
    (ok : Proof Δ (Witness.supports xs z A))
    (rows : Proof Δ (entries N p s log dir w σ z i A)) :
    Proof Δ ((emit dir w σ z i A).correct N p s log w (quoted σ A)) := by
  match A with
  | .atom (.eq a b) => exact (Built.atomic (D := .eq a b) h ok).correct
  | .atom (.lt a b) => exact (Built.atomic (D := .lt a b) h ok).correct
  | .neg B => exact (Built.negative (σ := σ) (A := B) (x := (dir (i+3)).1)
      (z := (dir (i+3)).2) rows).correct
  | .conj B C =>
    have l := emitProof (z := fst z) (i := i+2) dir B (h.restrict (Nat.le_max_left _ _))
      (.conjLeft ok) (.conjLeft rows)
    have r := emitProof (z := snd z) (i := i+2+(Answers.table B).length) dir C
      (h.restrict (Nat.le_max_right _ _)) (.conjRight ok) (.conjRight rows)
    exact (Built.join (Output.build l) (Output.build r)).correct
  | .ex B =>
    have d := emitProof (z := snd z) (i := i+2) dir B
      ((h.extend (fst z)).restrict (by simp only [Signed.Formula.arity]; omega)) ok rows
    exact (Built.number (fst z) (A := B) (σ := σ) (Output.build d)).correct
termination_by structural A

end TimeTravelZF.Inaccessible.Induction.NumericBridge
