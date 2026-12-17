import TimeTravelZF.TripAgreementProofTreeDepthLedgerSealBackStates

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

namespace Seal.Back
open Support.Check (rep)
variable {tape arg out : Term n}


namespace Uniform

/-- A continuation with a finite list of possible outputs. The list can
depend on the input terms. It is fixed before a branch assumption is made. -/
structure Candidates (X : Term n → Formula n) (Δ : List (Formula n))
    (shape : Formula n → Formula n := id) where
  terms : List (Term n)
  run : ∀ {R : Formula n},
    (∀ {Θ : List (Formula n)} {z : Term n}, z ∈ terms → Proof Θ (X z) → Proof Θ R) →
    Proof Δ (shape R)

namespace Candidates
variable {X : Term n → Formula n} {A B C : Formula n → Formula n}

def emit (z : Term n) (ok : Proof Δ (X z)) : Candidates X Δ :=
  ⟨[z],fun use => use (List.mem_singleton_self z) ok⟩

def close (elim : ∀ {R : Formula n}, Proof Δ (A R)) : Candidates X Δ A :=
  ⟨[],fun _ => elim⟩

def map {Θ : List (Formula n)} (h : Candidates X Θ A)
    (f : ∀ {R : Formula n}, Proof Θ (A R) → Proof Δ (B R)) : Candidates X Δ B :=
  ⟨h.terms,fun use => f (h.run use)⟩

def combine {Θ Γ : List (Formula n)} (l : Candidates X Θ A) (r : Candidates X Γ B)
    (f : ∀ {R : Formula n}, Proof Θ (A R) → Proof Γ (B R) → Proof Δ (C R)) : Candidates X Δ C :=
  ⟨l.terms ++ r.terms,fun use => f (l.run (fun h => use (List.mem_append_left _ h)))
    (r.run (fun h => use (List.mem_append_right _ h)))⟩

def branch {P Q : Formula n} (h : Proof Δ (.imp P.neg Q))
    (l : Candidates X (P :: Δ)) (r : Candidates X (Q :: Δ)) : Candidates X Δ :=
  combine l r (fun l r => casesOf h l r)

def introduce {P : Formula n} (h : Candidates X (P :: Δ) A) :
    Candidates X Δ (fun R => .imp P (A R)) :=
  map h (fun a => .impIntro a)

def applyAt {P : Formula n} (h : Candidates X Δ (fun R => .imp P (A R)))
    (ok : Proof Δ P) : Candidates X Δ A :=
  map h (fun a => .impElim a ok)

/-- This also covers a finite book indexed by proofs of membership. -/
def family {α : Type} (xs : List α) (Θ : α → List (Formula n)) (F : α → Formula n → Formula n)
    (h : ∀ i, i ∈ xs → Candidates X (Θ i) (F i))
    (f : ∀ {R : Formula n}, (∀ i, i ∈ xs → Proof (Θ i) (F i R)) → Proof Δ (A R)) :
    Candidates X Δ A where
  terms := xs.attach.flatMap fun i => (h i.val i.property).terms
  run use := f (fun i hi => (h i hi).run (fun mem => use
    (List.mem_flatMap.mpr ⟨⟨i,hi⟩,List.mem_attach _ _,mem⟩)))

def hit (test : Program 2) (key z : Term n) := Formula.eq (.binary test z key) .one

def choose (test : Program 2) (key : Term n) : List (Term n) → Term n
  | [] => .zero
  | x :: xs => Path.pick (Commute.delta (.binary test x key) .one) x (choose test key xs)

variable {test : Program 2} {key : Term n}

theorem success {L : List (Term n)} (mem : z ∈ L) (ok : Proof Δ (hit test key z)) :
    Nonempty (Proof Δ (hit test key (choose test key L))) := by
  induction L generalizing Δ with
  | nil => contradiction
  | cons a L ih =>
    let P := hit test key a
    have left : Proof (P :: Δ) (hit test key (choose test key (a :: L))) :=
      (mapTwo test (Path.yes (x := .binary test a key) (y := .one) assumeEq a
        (choose test key L)) (.refl key)).eqTrans assumeEq
    have no : Proof (P.neg :: Δ) P.neg := .logical (.premise .zero)
    suffices Nonempty (Proof (P.neg :: Δ) (hit test key (choose test key (a :: L)))) by
      obtain ⟨right⟩ := this
      exact ⟨casesOf (P := P) (Q := P.neg) (.impIntro (.logical (.premise .zero))) left right⟩
    rcases List.mem_cons.mp mem with eq | tail
    · subst z
      exact ⟨.absurd (.impElim no (PRA.under _ ok))⟩
    · obtain ⟨prior⟩ := ih tail (PRA.under P.neg ok)
      exact ⟨(mapTwo test (Path.no no a (choose test key L)) (.refl key)).eqTrans prior⟩

/-- Only the derivation is selected from Nonempty. The output term
is given by choose, independently of any proof or membership evidence. -/
noncomputable def select (h : Candidates (hit test key) Δ) :
    Proof Δ (hit test key (choose test key h.terms)) :=
  h.run (fun mem ok => Classical.choice (success mem ok))

end Candidates

end Uniform
end Seal.Back
end Ledger
end Depth
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
