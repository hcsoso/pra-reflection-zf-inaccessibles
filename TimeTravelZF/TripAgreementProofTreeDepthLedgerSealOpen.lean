import TimeTravelZF.TripAgreementProofTreeDepthLedgerSealImages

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

/-- A copied seal can be compared with different but physically equal endpoints. -/
def receiveImages (a b u v k z : Term n) (h : Proof Δ (images s d i j x y))
    (l : Proof Δ (agrees (result s a b u v k z) t (plus (width u) x)))
    (r : Proof Δ (agrees (result s a b u v k z) w (plus (width u) y))) :
    Proof Δ (images (result s a b u v k z) (copy d (width u) (cap a)) i j t w) :=
  changeImages (Floyd.tripPhysical _ _ _ _ _ _ _) (shiftImages _ _ _ _ _ _ h)
    (Physical.backward l) (Physical.backward r)

/-- Only the member coordinate needs a lower edge. The pivot identifies the
page but need not itself be glued to the live target. -/
def openRows (z : Term n) (tail : Proof Δ (Rows.pending s u a v g p q))
    (data : Proof Δ (images s d i j x y))
    (l : Proof Δ (validAt (width u) i)) (down : Proof Δ (mem (pastDown u) (pair i j))) :
    Proof Δ (Rows.done (result s a d u v j z) (push i g) (push i p)
      (shift (push x q) (width u))) := by
  have hit := Proof.conjLeft data
  have edge := Proof.conjRight hit
  exact Rows.openSeal z tail l (.conjLeft edge) (.conjLeft (.conjRight edge))
    (.conjLeft hit) down (.conjRight (.conjRight edge))

open ObjectWalk ObjectWalk.Joint
def openBody {m : Term n} (z : Term n) (rows : Proof Δ (ObjectWalk.Mixed.exactRows s u a v h p m))
    (len : Proof Δ (.eq (mask m) (mask p)))
    (old : Proof Δ (ObjectWalk.Joint.valid (tagTerm 10 f) (tagTerm 10 g) s m q))
    (data : Proof Δ (images s d i j x y))
    (l : Proof Δ (validAt (width u) i)) (down : Proof Δ (mem (pastDown u) (pair i j))) :
    Proof Δ (ObjectWalk.Joint.valid f g (result s a d u v j z)
      (push i p) (shift (push x q) (width u))) := by
  have hit := Proof.conjLeft data
  have edge := Proof.conjRight hit
  exact ObjectWalk.Mixed.sealed rows len old l (.conjLeft edge) (.conjLeft (.conjRight edge))
    (.conjLeft hit) down (.conjRight (.conjRight edge)) z

end Seal
end Ledger
end Depth
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
