import TimeTravelZF.TripAgreementProofTreeDepthLedgerSealTapeTest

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

namespace Seal.TapeGeometry
open Path.Copy (L)
variable {tape more bound e : Term n}

def carry (D : Stay.Prefix (rise s) (rise t)) (E : Extends (rise labels) (rise next))
    (M : Geometry.Moves (rise s) (rise t))
    (sync : Proof Δ (Stay.synced labels s))
    (body : Proof Δ (Body.holds labels tape bound N p s log w f x c))
    (geo : Proof Δ (Geometry.ok labels s c)) :
    Proof Δ (Geometry.ok next t c) := by
  have arg := Proof.conjLeft (Proof.conjRight (Body.read body))
  have prior := Proof.conjLeft arg
  have facts := Proof.conjRight (Proof.conjRight (Proof.conjRight prior))
  exact GeometryKeep.preserve D E M (.conjLeft prior) (.conjIntro sync geo) facts

def reopen (a d v j z : Term n)
    (old : Proof Δ (Records.valid labels tape N p s log))
    (sync : Proof Δ (.eq (size labels) (Support.clock s))) (board : Proof Δ (Color.Checked.state s))
    (geo : Proof Δ (valid labels tape s)) (h : Proof Δ (check s tape bound i b e)) :
    Proof Δ (Geometry.ok labels (result s a d (Records.savedPage s tape e) v j z)
      (Records.savedTree s tape e)) := by
  have data := Proof.conjRight (Records.lookup old h)
  refine carry ?_ (fun h => h) ?_ (Stay.saved sync board (Color.slotMem (.conjLeft data)))
    (.conjRight data) (lookup geo h)
  · rw [Cert.riseView,Cert.riseResult]
    exact Stay.restore _ _ _ _ _ _ _
  · rw [Cert.riseView,Cert.riseResult]
    exact Geometry.Moves.thaw _ _ _ _ _ _ _

def evolve (E : Extends (rise labels) (rise next))
    (sync : Proof Δ (.eq (size labels) (Support.clock s))) (board : Proof Δ (Color.Checked.state s))
    (old : Proof Δ (Records.valid labels tape N p s log))
    (geo : Proof Δ (valid labels tape s)) : Proof Δ (valid next tape t) := by
  let i := Inputs.witness (Entries.step inspect) (size tape) (pair tape (pair next t))
  let P := Inputs.inRange tape i
  let Q := nonzeroTerm (Env.get tape i)
  have hit := Inputs.available (Δ := P :: Δ) (g := tape) (i := i) assumeEq
  have data := Proof.impElim (PRA.under Q (Records.decode (Entries.get (PRA.under P old) hit))) (branchAssumption _)
  have prior := Proof.impElim (PRA.under Q (decode (Entries.get (PRA.under P geo) hit))) (branchAssumption _)
  have page := Stay.saved (PRA.under Q (PRA.under P sync)) (PRA.under Q (PRA.under P board))
    (Color.slotMem (Proof.conjLeft data))
  refine Entries.build (.impIntro (encode (.impIntro (carry ?_ E ?_ page (.conjRight data) prior))))
  · rw [Cert.riseView,Cert.riseView]
    exact Stay.archive _ _ _
  · rw [Cert.riseView,Cert.riseView]
    exact Geometry.Moves.viewEq _ _ _

end Seal.TapeGeometry
end Ledger
end Depth
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
