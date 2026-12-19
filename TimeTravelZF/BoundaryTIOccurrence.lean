import TimeTravelZF.BoundaryTIFrontier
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

/-- An entire subtable, with both signs and every repeated occurrence. -/
def Position (T : Signed.Formula) (i : Nat) (A : Signed.Formula) :=
  ∀ {j : Nat} {e : Entry}, (table A)[j]? = some e → (table T)[i+j]? = some e

theorem Position.root (A : Signed.Formula) : Position A 0 A := by
  intro j e h
  simpa using h

theorem Position.positive (p : Position T i A) : (table T)[i]? = some ⟨true,A⟩ :=
  p (j := 0) (by rw [Answers.table.eq_def]; rfl)

theorem Position.neg (p : Position T i (.neg A)) : Position T (i+2) A := by
  intro j e h
  rw [Nat.add_assoc,Nat.add_comm 2 j]
  apply p
  rw [Answers.table.eq_def]; exact h

theorem Position.ex (p : Position T i (.ex A)) : Position T (i+2) A := by
  intro j e h
  rw [Nat.add_assoc,Nat.add_comm 2 j]
  apply p
  rw [Answers.table.eq_def]; exact h

theorem Position.left (p : Position T i (.conj A B)) : Position T (i+2) A := by
  intro j e h
  rw [Nat.add_assoc,Nat.add_comm 2 j]
  apply p
  rw [Answers.table.eq_def]
  change (table A ++ table B)[j]? = some e
  rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp h).choose]
  exact h

theorem Position.right (p : Position T i (.conj A B)) :
    Position T (i+2+(table A).length) B := by
  intro j e h
  rw [show i+2+(table A).length+j = i+((table A).length+j+2) by omega]
  apply p
  rw [Answers.table.eq_def]
  change (table A ++ table B)[(table A).length+j]? = some e
  rw [List.getElem?_append_right (by omega),Nat.add_sub_cancel_left]
  exact h

def publish (p : Position T i A) (scope : A.arity ≤ xs.length)
    (yes : Proof Δ (NumberTerms.formula xs A)) :
    Proof Δ (oracle T (.numeral i) (pack xs)) := by
  have data := putAll [] xs (s := true) (A := A) yes
  have bound : A.arity ≤ width T := enough (List.mem_of_getElem? p.positive)
  rw [List.nil_append,vectorSame (pack xs) scope bound] at data
  exact inject p.positive data

end TimeTravelZF.Inaccessible.Induction.NumericBridge
