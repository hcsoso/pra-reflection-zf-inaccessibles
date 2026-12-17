import TimeTravelZF.TripAgreementProofTreeDepthLedgerSealBackFields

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

def ordinaryTag (z : Term n) := Formula.eq (fst z) .zero

def check (driver : Program 4) (z key : Term n) :=
  Formula.conj (.imp (ordinaryTag z) (Run.read driver z key))
    (.imp (ordinaryTag z).neg (Return.read driver z key))

def schema (driver : Program 4) : Formula 2 := check driver (.var 0) (.var 1)
def test (driver : Program 4) := Test.code (schema driver)

theorem free (driver : Program 4) : QuantifierFree (schema driver) :=
  .conj (.imp (.eq _ _) (ordinaryFree _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _))
    (.imp (.imp (.eq _ _) .falsum) (pendingFree _ _ _ _ _ _ _ _ _ _ _ _ _ _))

theorem inst (driver : Program 4) (z key : Term n) :
    (schema driver).subst (Path.binaryArgs z key) = check driver z key := by
  simp only [schema,check,ordinaryTag,Run.read,Return.read,Formula.neg,Formula.subst,
    ordinarySubst,pendingSubst,slotSubst,fst,snd,Term.subst_unary,Term.subst_zero,Term.subst]
  rfl

def accepts (driver : Program 4) (p i z : Term n) :=
  Candidates.hit (test driver) (pair p i) z

def give (h : Proof Δ (check driver z (pair p i))) : Proof Δ (accepts driver p i z) := by
  rw [← inst] at h
  exact (Test.correct _ (free driver)).give h

def take (h : Proof Δ (accepts driver p i z)) : Proof Δ (check driver z (pair p i)) := by
  rw [← inst]
  exact (Test.correct _ (free driver)).take h

def ordinaryHit (h : Proof Δ (ordinary driver p i labels tape g s x ctx pc w xs log stack trees ann refs ms cs)) :
    Proof Δ (accepts driver p i (Run.pack labels tape g s x ctx pc w xs log stack trees ann refs ms cs)) := by
  refine give (.conjIntro (.impIntro (PRA.under _ (Run.present h))) (.impIntro (.absurd ?_)))
  exact .impElim (.logical (.premise .zero)) (pairFields.left _ _)

def returnHit (h : Proof Δ (pending driver p i labels tape g s log stack trees t r arg out)) :
    Proof Δ (accepts driver p i (Return.pack labels tape g s log stack trees t r arg out)) := by
  refine give (.conjIntro (.impIntro (.absurd ?_)) (.impIntro (PRA.under _ (Return.present h))))
  exact .impElim (.succNotZero .zero) ((pairFields.left _ _).symmEq.eqTrans assumeEq)

namespace Run

def normalize (h : Proof Δ (read driver z (pair p i))) :
    Proof Δ (ordinary driver p i (slot 0 z) (slot 1 z) (slot 2 z) (slot 3 z) (slot 4 z) (slot 5 z) (slot 6 z) (slot 7 z) (slot 8 z) (slot 9 z) (slot 10 z) (slot 11 z) (slot 12 z) (slot 13 z) (slot 14 z) (slot 15 z)) := by
  unfold read at h
  rw [← inst] at h ⊢
  refine Annotation.transport (A := schema driver) (ordinaryFree _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _) ?_ h
  exact consEq (pairFields.left _ _) (consEq (pairFields.right _ _)
    (consEq (.refl _) (consEq (.refl _) (consEq (.refl _) (consEq (.refl _) (consEq (.refl _) (consEq (.refl _) (consEq (.refl _) (consEq (.refl _) (consEq (.refl _) (consEq (.refl _) (consEq (.refl _) (consEq (.refl _) (consEq (.refl _) (consEq (.refl _) (consEq (.refl _) (consEq (.refl _) (fun j => Fin.elim0 j))))))))))))))))))

end Run

namespace Return

def normalize (h : Proof Δ (read driver z (pair p i))) :
    Proof Δ (pending driver p i (slot 0 z) (slot 1 z) (slot 2 z) (slot 3 z) (slot 4 z) (slot 5 z) (slot 6 z) (slot 7 z) (slot 8 z) (slot 9 z) (slot 10 z)) := by
  unfold read at h
  rw [← inst] at h ⊢
  refine Annotation.transport (A := schema driver) (pendingFree _ _ _ _ _ _ _ _ _ _ _ _ _ _) ?_ h
  exact consEq (pairFields.left _ _) (consEq (pairFields.right _ _)
    (consEq (.refl _) (consEq (.refl _) (consEq (.refl _) (consEq (.refl _) (consEq (.refl _) (consEq (.refl _) (consEq (.refl _) (consEq (.refl _) (consEq (.refl _) (consEq (.refl _) (consEq (.refl _) (fun j => Fin.elim0 j)))))))))))))

end Return

def chain {α : Type} {xs ys zs : List α} (e : Embedding xs ys) (d : Embedding ys zs) :
    Embedding xs zs :=
  match d with
  | .empty => e
  | .skip a d => .skip a (chain e d)
  | .keep a d =>
    match e with
    | .skip _ e => .skip a (chain e d)
    | .keep _ e => .keep a (chain e d)

def liftHandlers {Θ : List (Formula n)} (e : Embedding Δ Θ) (h : Successors Δ driver p i R) :
    Successors Θ driver p i R where
  next := fun d => h.next (chain e d)
  special := fun d => h.special (chain e d)

def useHit (ih : Successors Δ driver p i R) (h : Proof Δ (accepts driver p i z)) : Proof Δ R := by
  have raw := take h
  let P := ordinaryTag z
  refine casesOf (P := P) (Q := P.neg) (.impIntro (.logical (.premise .zero))) ?_ ?_
  · have state := Proof.impElim (PRA.under P (Proof.conjLeft raw)) assumeEq
    exact resume (liftHandlers (.skip _ (.ident Δ)) ih) (Run.normalize state)
  · have state := Proof.impElim (PRA.under P.neg (Proof.conjRight raw)) (.logical (.premise .zero))
    exact resumeReturn (liftHandlers (.skip _ (.ident Δ)) ih) (Return.normalize state)

def legal (h : Proof Δ (accepts driver p i z)) :
    Proof Δ ((source driver).data.legalAt p (.unary .succ i)) :=
  useHit (finishAt driver p i) h

end Uniform
end Seal.Back
end Ledger
end Depth
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
