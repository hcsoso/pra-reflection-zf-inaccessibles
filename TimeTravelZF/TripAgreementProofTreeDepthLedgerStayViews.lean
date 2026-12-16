import TimeTravelZF.TripAgreementProofTreeDepthLedgerStayStep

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

namespace Stay
variable {dst : Term n}

open Context (checks)
def current (sizeEq : Proof Δ (.eq (size labels) (Support.clock s)))
    (board : Proof Δ (Color.Checked.state s)) : Proof Δ (synced labels s) :=
  .conjIntro sizeEq (.conjRight (.conjLeft (.conjLeft board)))

def saved (sizeEq : Proof Δ (.eq (size labels) (Support.clock s)))
    (board : Proof Δ (Color.Checked.state s)) (hit : Proof Δ (mem (fst s) u)) :
    Proof Δ (synced labels (view s u)) :=
  .conjIntro (sizeEq.eqTrans (mapOne Lists.size (pairFields.left _ _).symmEq))
    (.conjRight (Color.Boards.get (.conjRight (.conjLeft board)) (Reindex.search hit)))

def drawRows (x k : Term n) (E : Extends (rise labels) (rise next))
    (old : Proof Δ (checks N p s log y ctx xs cs)) (sync : Proof Δ (synced labels s))
    (h : Proof Δ (TreeCheck.aligned labels s ctx xs cs)) :
    Proof Δ (TreeCheck.aligned next (output N s x k) ctx xs cs) := by
  refine rows ?_ E old sync h
  rw [Cert.riseOutput]
  exact draw _ _ _ _

def cut (g : Term n) (E : Extends (rise labels) (rise next))
    (old : Proof Δ (checks N p s log y ctx xs cs)) (sync : Proof Δ (synced labels s))
    (h : Proof Δ (TreeCheck.aligned labels s ctx xs cs)) :
    Proof Δ (TreeCheck.aligned next (view (Exit.dst N s g) (Exit.page N s g)) ctx xs cs) := by
  refine rows ?_ E old sync h
  rw [Cert.riseView,Cert.risePage]
  exact save _ _ _ _

def keep (t : Term n) (E : Extends (rise labels) (rise next))
    (old : Proof Δ (checks N p (view s u) log y ctx xs cs))
    (sync : Proof Δ (synced labels (view s u)))
    (h : Proof Δ (TreeCheck.aligned labels (view s u) ctx xs cs)) :
    Proof Δ (TreeCheck.aligned next (view t u) ctx xs cs) := by
  refine rows ?_ E old sync h
  rw [Cert.riseView,Cert.riseView]
  exact archive _ _ _

def resume (a d v j z : Term n)
    (old : Proof Δ (checks N p (view s u) log y ctx xs cs))
    (sync : Proof Δ (synced labels (view s u)))
    (h : Proof Δ (TreeCheck.aligned labels (view s u) ctx xs cs)) :
    Proof Δ (TreeCheck.aligned labels (result s a d u v j z) ctx xs cs) := by
  refine rows ?_ (fun h => h) old sync h
  rw [Cert.riseView,Cert.riseResult]
  exact restore _ _ _ _ _ _ _

end Stay
end Ledger
end Depth
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
