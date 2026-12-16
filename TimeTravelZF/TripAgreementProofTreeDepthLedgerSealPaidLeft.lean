import TimeTravelZF.TripAgreementProofTreeDepthLedgerSealPaid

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
namespace Seal.Match
open Support.Check.Origin (insMatrix leftHole unbind second)
open Support.Check (rep)
open Support.Check.Scope (bodyOf)
variable {tape bound e note ref payload m : Term n}

def changeShift (eq : Proof Δ (.eq a b))
    (ok : Proof Δ (entryAt N p s log k (shift q a) g (.binary sendCode x a) t r (shift m a))) :
    Proof Δ (entryAt N p s log k (shift q b) g (.binary sendCode x b) t r (shift m b)) := by
  have eqQ := mapTwo shiftSlots (.refl q) eq
  have eqX := mapTwo sendCode (.refl x) eq
  have eqM := mapTwo shiftSlots (.refl m) eq
  unfold entryAt at ok ⊢
  rw [← Track.Batch.instantiate] at ok ⊢
  refine Annotation.transport Track.Batch.freePattern ?_ ok
  exact (consEq (.refl _) (consEq (.refl _) (consEq (.refl _) (consEq (.refl _) (consEq (.refl _) (consEq eqQ (consEq (.refl _) (consEq eqX (consEq (.refl _) (consEq (.refl _) (consEq eqM (consEq (.refl _) (consEq (.refl _) (consEq (.refl _) (fun i => Fin.elim0 i)))))))))))))))

def denialLeft (D : Support.Check.Origin.Side Δ N s labels f t r
      (leftHole (bodyOf (Annotation.frame t))))
    (lengths : Proof Δ (WidthCheck.valid (Mixed.boardFor s t)))
    (old : Proof Δ (Records.valid labels tape N p (Mixed.boardFor s t) log))
    (guard : Proof Δ (check (Mixed.boardFor s t) tape bound x (rep (Annotation.frame t)) e))
    (arg : Proof Δ (entryAt N p (Mixed.boardFor s t) log k q
      (neg (insMatrix (bodyOf (Annotation.frame t)))) payload note ref m)) :
    let v := Annotation.frame t
    let u := Mixed.boardFor s t
    let y := rep v
    let key := Exit.key v
    let dst := destination N u tape e y key
    let len := Term.binary markWidth u (fst (rhs e))
    Proof Δ (entryAt N p dst log k (shift q len) (neg (insMatrix (bodyOf v)))
      (.binary sendCode payload len)
      (moved (Support.point N y key .zero) (Records.savedPage u tape e) note) ref (shift m len)) := by
  let c := bodyOf (Annotation.frame t)
  have bd := second (unbind (withinSelf (Δ := Δ) (Denials.rank (leftHole c))))
  have pay := replaceBound (full N (rep (Annotation.frame t)) (Exit.key (Annotation.frame t))).symmEq
    (.refl _) D.reply.paid
  exact changeShift (WidthCheck.exactShift lengths old guard).symmEq (entryPaid arg pay bd)

end Seal.Match
end Ledger
end Depth
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
