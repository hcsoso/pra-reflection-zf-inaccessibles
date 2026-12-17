import TimeTravelZF.TripAgreementProofTreeDepthLedgerSealFullSetDispatch

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}

namespace TreeScan.Travel.Agreement
open Script.Scan Grid Birth Anchor
variable {s N g h x y t a b c d i j r u v z k m p l w f q : Term n}

namespace ProofTree
open Inputs Inputs.Archive Inputs.Archive.Links
open Cert (header pointer details)
open Track.Batch (baseAt testAt)
open Annotation (consEq)
variable {log : Term n}
namespace Depth
open Library
open Reindex Lowering Placement Funding
open Cert.Vault.Special
variable {ctx xs ann refs stack trees ms cs pc : Term n} {R : Formula n}
open Exit Annotation
variable {driver : Program 4} {gate : Program 1}
open Track.Batch

open Inputs (pick)
open Library.Encode Source.Quote
variable {idx o m : Nat} {path : List Bool} {Γ : Ctx}
namespace Ledger
variable {labels next flag mark : Term n}
namespace Ground
open Arithmetic.PRA
variable {ν : Nat}
/- EvaluationProof.Evaluation specialized to numeral inputs under arbitrary
   open assumptions. This only constructs proofs of fixed computations. -/

def tuple (ν : Nat) (xs : Fin m → Nat) (i : Fin m) : Term ν := .numeral (xs i)

abbrev Evaluates (D : List (Formula ν)) (f : Program m) :=
  ∀ xs : Fin m → Nat, Proof D (.eq (.app f (tuple ν xs)) (.numeral (f.eval xs)))

abbrev EvaluatesArgs (D : List (Formula ν)) (gs : Arguments n m) :=
  ∀ (xs : Fin n → Nat) (i : Fin m),
    Proof D (.eq (argumentTerms (tuple ν xs) gs i) (.numeral (gs.eval xs i)))

variable {D : List (Formula ν)}

private def successor : Evaluates D .succ := by
  intro xs
  have e : tuple ν xs = Fin.cases (.numeral (xs 0)) Fin.elim0 := by
    funext i
    exact Fin.cases rfl (fun j ↦ Fin.elim0 j) i
  rw [e]
  exact .refl _

private def compose (f : Program m) (gs : Arguments n m)
    (outer : Evaluates D f) (inner : EvaluatesArgs D gs) : Evaluates D (.comp f gs) :=
  fun xs ↦ Proof.eqTrans
    (Proof.replaceArgs (ys := tuple ν (gs.eval xs)) (.equation (.comp f gs (tuple ν xs))) (inner xs))
    (outer (gs.eval xs))

private def counter (initialProgram : Program n) (step : Program (n + 2))
    (xs : Fin n → Nat) (k : Nat) : Nat :=
  Nat.rec (initialProgram.eval xs)
    (fun i last ↦ step.eval (Fin.cases i (Fin.cases last xs))) k

/-- The previous value is argument 1. The predecessor in slot 0 and the parameters
in the remaining slots are already numerals. -/
private def atCounter (initialProgram : Program n) (step : Program (n + 2))
    (hb : Evaluates D initialProgram) (hs : Evaluates D step) (xs : Fin n → Nat) (k : Nat) :
    Proof D (.eq (.app (.recNat initialProgram step) (Fin.cases (.numeral k) (tuple ν xs)))
      (.numeral (counter initialProgram step xs k))) := by
  induction k with
  | zero => exact Proof.eqTrans (.equation (.recZero initialProgram step (tuple ν xs))) (hb xs)
  | succ k ih =>
    let args : Fin (n + 2) → Nat := Fin.cases k (Fin.cases (counter initialProgram step xs k) xs)
    let old : Term ν := .app (.recNat initialProgram step) (Fin.cases (.numeral k) (tuple ν xs))
    let start : Fin (n + 2) → Term ν := Fin.cases (.numeral k) (Fin.cases old (tuple ν xs))
    have slots (i : Fin (n + 2)) : Proof D (.eq (start i) (tuple ν args i)) := by
      refine Fin.cases (.refl _) (fun j ↦ ?_) i
      exact Fin.cases ih (fun _ ↦ .refl _) j
    exact Proof.eqTrans
      (Proof.replaceArgs (.equation (.recSucc initialProgram step (tuple ν xs) (.numeral k))) slots)
      (hs args)

private def recursion (initialProgram : Program n) (step : Program (n + 2))
    (hb : Evaluates D initialProgram) (hs : Evaluates D step) : Evaluates D (.recNat initialProgram step) := by
  intro xs
  let tail := fun i : Fin n ↦ xs i.succ
  have e : tuple ν xs = Fin.cases (.numeral (xs 0)) (tuple ν tail) := by
    funext i
    exact Fin.cases rfl (fun _ ↦ rfl) i
  rw [e]
  exact atCounter initialProgram step hb hs tail (xs 0)

mutual

  /-- Structural recursion on the given program, with no object-level evaluation oracle. -/
  def program : {m : Nat} → (f : Program m) → Evaluates D f
    | _, .zero _ => fun xs ↦ .equation (.zero (tuple ν xs))
    | _, .succ => successor
    | _, .proj i => fun xs ↦ .equation (.proj i (tuple ν xs))
    | _, .comp f gs => compose f gs (program f) (arguments gs)
    | _, .recNat initialProgram step => recursion initialProgram step (program initialProgram) (program step)

  def arguments : {n m : Nat} → (gs : Arguments n m) → EvaluatesArgs D gs
    | _, _, .nil => fun _ i ↦ Fin.elim0 i
    | _, _, .cons f gs => fun xs i ↦ Fin.cases (program f xs) (arguments gs xs) i

end


def unary (f : Program 1) (a : Nat) :
    Proof Δ (.eq (.unary f (.numeral a)) (.numeral (f.eval (Fin.cases a Fin.elim0)))) := by
  have h := program (D := Δ) f (Fin.cases a Fin.elim0)
  have e : tuple n (Fin.cases a Fin.elim0 : Fin 1 → Nat) = Fin.cases (.numeral a) Fin.elim0 := by
    funext i
    exact Fin.cases rfl (fun j => Fin.elim0 j) i
  rw [e] at h
  exact h

def binary (f : Program 2) (a b : Nat) :
    Proof Δ (.eq (.binary f (.numeral a) (.numeral b)) (.numeral (f.eval (Stopping.two a b)))) := by
  have h := program (D := Δ) f (Stopping.two a b)
  have e : tuple n (Stopping.two a b) = Fin.cases (.numeral a) (Fin.cases (.numeral b) Fin.elim0) := by
    funext i
    refine Fin.cases rfl (fun j => ?_) i
    exact Fin.cases rfl (fun k => Fin.elim0 k) j
  rw [e] at h
  exact h
end Ground
end Ledger
end Depth
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
