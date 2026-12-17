import TimeTravelZF.TripAgreementProofTreeDepthLedgerSealBackSubstitution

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

def slot (j : Nat) (z : Term n) : Term n :=
  match j with
  | 0 => fst (snd z)
  | k+1 => slot k (snd z)

theorem slotSubst {d : Nat} (σ : Fin n → Term d) (j : Nat) (z : Term n) :
    (slot j z).subst σ = slot j (z.subst σ) := by
  induction j generalizing z with
  | zero => simp only [slot,fst,snd,Term.subst_unary]
  | succ k ih => simp only [slot,ih,snd,Term.subst_unary]

namespace Run

def pack (labels tape g s x ctx pc w xs log stack trees ann refs ms cs : Term n) := pair .zero (pair labels (pair tape (pair g (pair s (pair x (pair ctx (pair pc (pair w (pair xs (pair log (pair stack (pair trees (pair ann (pair refs (pair ms (pair cs .zero))))))))))))))))

def read (driver : Program 4) (z key : Term n) :=
  ordinary driver (fst key) (snd key) (slot 0 z) (slot 1 z) (slot 2 z) (slot 3 z) (slot 4 z) (slot 5 z) (slot 6 z) (slot 7 z) (slot 8 z) (slot 9 z) (slot 10 z) (slot 11 z) (slot 12 z) (slot 13 z) (slot 14 z) (slot 15 z)

def vals (p i labels tape g s x ctx pc w xs log stack trees ann refs ms cs : Term n) : Fin 18 → Term n :=
  (Fin.cases p (Fin.cases i (Fin.cases labels (Fin.cases tape (Fin.cases g (Fin.cases s (Fin.cases x (Fin.cases ctx (Fin.cases pc (Fin.cases w (Fin.cases xs (Fin.cases log (Fin.cases stack (Fin.cases trees (Fin.cases ann (Fin.cases refs (Fin.cases ms (Fin.cases cs Fin.elim0))))))))))))))))))

def schema (driver : Program 4) : Formula 18 :=
  ordinary driver (.var 0) (.var 1) (.var 2) (.var 3) (.var 4) (.var 5) (.var 6) (.var 7) (.var 8) (.var 9) (.var 10) (.var 11) (.var 12) (.var 13) (.var 14) (.var 15) (.var 16) (.var 17)

theorem inst (driver : Program 4) (p i labels tape g s x ctx pc w xs log stack trees ann refs ms cs : Term n) :
    (schema driver).subst (vals p i labels tape g s x ctx pc w xs log stack trees ann refs ms cs) = ordinary driver p i labels tape g s x ctx pc w xs log stack trees ann refs ms cs := by
  unfold schema
  rw [ordinarySubst]
  rfl

set_option maxHeartbeats 1800000 in
def present (old : Proof Δ (ordinary driver p i labels tape g s x ctx pc w xs log stack trees ann refs ms cs)) :
    Proof Δ (read driver (pack labels tape g s x ctx pc w xs log stack trees ann refs ms cs) (pair p i)) := by
  let z := pack labels tape g s x ctx pc w xs log stack trees ann refs ms cs
  have e0 := Annotation.tail (Proof.refl (Δ := Δ) z)
  have e1 := Annotation.tail e0
  have e2 := Annotation.tail e1
  have e3 := Annotation.tail e2
  have e4 := Annotation.tail e3
  have e5 := Annotation.tail e4
  have e6 := Annotation.tail e5
  have e7 := Annotation.tail e6
  have e8 := Annotation.tail e7
  have e9 := Annotation.tail e8
  have e10 := Annotation.tail e9
  have e11 := Annotation.tail e10
  have e12 := Annotation.tail e11
  have e13 := Annotation.tail e12
  have e14 := Annotation.tail e13
  have e15 := Annotation.tail e14
  unfold read
  rw [← inst] at old ⊢
  refine Annotation.transport (A := schema driver) (ordinaryFree _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _) ?_ old
  have eqs : ∀ j, Proof Δ (.eq ((vals (fst (pair p i)) (snd (pair p i)) (slot 0 z) (slot 1 z) (slot 2 z) (slot 3 z) (slot 4 z) (slot 5 z) (slot 6 z) (slot 7 z) (slot 8 z) (slot 9 z) (slot 10 z) (slot 11 z) (slot 12 z) (slot 13 z) (slot 14 z) (slot 15 z)) j)
      ((vals p i labels tape g s x ctx pc w xs log stack trees ann refs ms cs) j)) :=
    (consEq (pairFields.left _ _) (consEq (pairFields.right _ _) (consEq (Annotation.head e0) (consEq (Annotation.head e1) (consEq (Annotation.head e2) (consEq (Annotation.head e3) (consEq (Annotation.head e4) (consEq (Annotation.head e5) (consEq (Annotation.head e6) (consEq (Annotation.head e7) (consEq (Annotation.head e8) (consEq (Annotation.head e9) (consEq (Annotation.head e10) (consEq (Annotation.head e11) (consEq (Annotation.head e12) (consEq (Annotation.head e13) (consEq (Annotation.head e14) (consEq (Annotation.head e15) (fun j => Fin.elim0 j)))))))))))))))))))
  exact fun j => (eqs j).symmEq

end Run


namespace Return

def pack (labels tape g s log stack trees t r arg out : Term n) := pair .one (pair labels (pair tape (pair g (pair s (pair log (pair stack (pair trees (pair t (pair r (pair arg (pair out .zero)))))))))))

def read (driver : Program 4) (z key : Term n) :=
  pending driver (fst key) (snd key) (slot 0 z) (slot 1 z) (slot 2 z) (slot 3 z) (slot 4 z) (slot 5 z) (slot 6 z) (slot 7 z) (slot 8 z) (slot 9 z) (slot 10 z)

def vals (p i labels tape g s log stack trees t r arg out : Term n) : Fin 13 → Term n :=
  (Fin.cases p (Fin.cases i (Fin.cases labels (Fin.cases tape (Fin.cases g (Fin.cases s (Fin.cases log (Fin.cases stack (Fin.cases trees (Fin.cases t (Fin.cases r (Fin.cases arg (Fin.cases out Fin.elim0)))))))))))))

def schema (driver : Program 4) : Formula 13 :=
  pending driver (.var 0) (.var 1) (.var 2) (.var 3) (.var 4) (.var 5) (.var 6) (.var 7) (.var 8) (.var 9) (.var 10) (.var 11) (.var 12)

theorem inst (driver : Program 4) (p i labels tape g s log stack trees t r arg out : Term n) :
    (schema driver).subst (vals p i labels tape g s log stack trees t r arg out) = pending driver p i labels tape g s log stack trees t r arg out := by
  unfold schema
  rw [pendingSubst]
  rfl

set_option maxHeartbeats 1800000 in
def present (old : Proof Δ (pending driver p i labels tape g s log stack trees t r arg out)) :
    Proof Δ (read driver (pack labels tape g s log stack trees t r arg out) (pair p i)) := by
  let z := pack labels tape g s log stack trees t r arg out
  have e0 := Annotation.tail (Proof.refl (Δ := Δ) z)
  have e1 := Annotation.tail e0
  have e2 := Annotation.tail e1
  have e3 := Annotation.tail e2
  have e4 := Annotation.tail e3
  have e5 := Annotation.tail e4
  have e6 := Annotation.tail e5
  have e7 := Annotation.tail e6
  have e8 := Annotation.tail e7
  have e9 := Annotation.tail e8
  have e10 := Annotation.tail e9
  unfold read
  rw [← inst] at old ⊢
  refine Annotation.transport (A := schema driver) (pendingFree _ _ _ _ _ _ _ _ _ _ _ _ _ _) ?_ old
  have eqs : ∀ j, Proof Δ (.eq ((vals (fst (pair p i)) (snd (pair p i)) (slot 0 z) (slot 1 z) (slot 2 z) (slot 3 z) (slot 4 z) (slot 5 z) (slot 6 z) (slot 7 z) (slot 8 z) (slot 9 z) (slot 10 z)) j)
      ((vals p i labels tape g s log stack trees t r arg out) j)) :=
    (consEq (pairFields.left _ _) (consEq (pairFields.right _ _) (consEq (Annotation.head e0) (consEq (Annotation.head e1) (consEq (Annotation.head e2) (consEq (Annotation.head e3) (consEq (Annotation.head e4) (consEq (Annotation.head e5) (consEq (Annotation.head e6) (consEq (Annotation.head e7) (consEq (Annotation.head e8) (consEq (Annotation.head e9) (consEq (Annotation.head e10) (fun j => Fin.elim0 j))))))))))))))
  exact fun j => (eqs j).symmEq

end Return

end Uniform
end Seal.Back
end Ledger
end Depth
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
