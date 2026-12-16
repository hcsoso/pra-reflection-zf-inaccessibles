import TimeTravelZF.TripAgreementProofTreeDepthLedgerSealDecode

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

namespace Seal
variable {tape bound e yes : Term n}

def copyCheck (a b u v k z : Term n) (h : Proof Δ (check s tape bound x y e)) :
    Proof Δ (check (result s a b u v k z) tape bound (plus (width u) x) (plus (width u) y)
      (.binary sendCode e (width u))) := by
  have loc₀ := readLoc (Proof.conjLeft (Proof.conjRight h))
  have data := Proof.conjRight (Proof.conjRight h)
  have eq := (mapTwo sendCode (Proof.conjLeft h) (Proof.refl (width u))).eqTrans
    (Env.sendFrozen 0 _ _ _ _)
  exact pack eq (writeLoc (loc₀.carry a b u v k z))
    (shiftImages _ _ _ _ _ _ (.conjLeft data))
    (reticket (carried _ _ _).time.symmEq (.refl _) (.conjRight data))

def extend (E : Extends tape next) (lt : Proof Δ (Internal.lower b bound))
    (h : Proof Δ (check s tape bound x y e)) : Proof Δ (check s next b x y e) :=
  .conjIntro (.conjLeft h) (.conjIntro (.conjLeft (.conjRight h))
    (.conjIntro (.conjLeft (.conjRight (.conjRight h)))
      (extendTicket E lt (.conjRight (.conjRight (.conjRight h))))))

def rebind (ok : Proof Δ (Floyd.physical s)) (left : Proof Δ (boundedSame s x i))
    (right : Proof Δ (boundedSame s y j)) (eq : Proof Δ (.eq e f))
    (h : Proof Δ (check s tape bound x y e)) : Proof Δ (check s tape bound i j f) :=
  pack (eq.symmEq.eqTrans (.conjLeft h)) (.conjLeft (.conjRight h))
    (changeImages ok (.conjLeft (.conjRight (.conjRight h))) left right)
    (.conjRight (.conjRight (.conjRight h)))

def drawCheck (N t k : Term n) (h : Proof Δ (check s tape bound x y e)) :
    Proof Δ (check (output N s t k) tape bound x y e) := by
  have prev := readLoc (Proof.conjLeft (Proof.conjRight h))
  exact pack (.conjLeft h) (writeLoc ⟨Birth.outputSlot N t k prev.key,
    Birth.outputSlot N t k prev.mark,prev.shape⟩)
    (drawImages _ _ _ (.conjLeft (.conjRight (.conjRight h))))
    (.conjRight (.conjRight (.conjRight h)))

def restoreCheck (t a b v k z : Term n) (h : Proof Δ (check s tape bound x y e)) :
    Proof Δ (check (result t a b (snd s) v k z) tape bound x y e) := by
  have prev := readLoc (Proof.conjLeft (Proof.conjRight h))
  exact pack (.conjLeft h) (writeLoc ⟨Denials.prefixSlot t a b v k z prev.key,
    Denials.prefixSlot t a b v k z prev.mark,prev.shape⟩)
    (restoreImages _ _ _ _ _ _ (.conjLeft (.conjRight (.conjRight h))))
    (.conjRight (.conjRight (.conjRight h)))

def freshCheck (N : Term n) (left : Proof Δ (boundedSame s i x)) (right : Proof Δ (boundedSame s j y))
    (row : Proof Δ (ticket tape bound (size (fst (Birth.roof N s))) (payload i j yes))) :
    Proof Δ (check (two N s) tape bound x y (code (count s) (.unary .succ (count s)) i j yes)) := by
  have data := bornImages N left right
  have head : Proof Δ (.eq i (fst (payload i j yes))) := (pairFields.left i (pair j yes)).symmEq
  have tail : Proof Δ (.eq j (fst (snd (payload i j yes)))) := (Annotation.head (pairFields.right i (pair j yes))).symmEq
  exact pack (.refl _) (writeLoc (Birth.located _ _))
    (.conjIntro (moveImage (.refl _) head (.conjLeft data)) (moveImage (.refl _) tail (.conjRight data)))
    (reticket (freshTime _ _).symmEq (.refl _) row)

end Seal
end Ledger
end Depth
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
