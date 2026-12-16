import TimeTravelZF.TripAgreementProofTreeDepthLedgerSealRecordRead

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

namespace Seal.Records
variable {tape more : Term n}
variable {bound : Term n}

def append (a : Term n) (old : Proof Δ (valid labels tape N p s log)) :
    Proof Δ (valid labels tape N p s (snoc log a)) := by
  refine Entries.move old ?_
  intro Γ x h
  have data := Proof.impElim (PRA.under (nonzeroTerm x) (decode h)) (branchAssumption _)
  exact encode (.impIntro (.conjIntro (.conjLeft data) (Body.append a (.conjRight data))))

def draw (a k : Term n) (E : Extends (rise labels) (rise next))
    (T : Extends (rise tape) (rise more))
    (sync : Proof Δ (.eq (size labels) (Support.clock s))) (board : Proof Δ (Color.Checked.state s))
    (old : Proof Δ (valid labels tape N p s log)) :
    Proof Δ (Entries.allAt inspect tape (params next more N p (output N s a k) log)) := by
  let cfg := params next more N p (output N s a k) log
  let i := Inputs.witness (Entries.step inspect) (size tape) (pair tape cfg)
  let P := Inputs.inRange tape i
  let Q := nonzeroTerm (Env.get tape i)
  have hit := Inputs.available (Δ := P :: Δ) (g := tape) (i := i) assumeEq
  have data := Proof.impElim (PRA.under Q (decode (Entries.get (PRA.under P old) hit))) (branchAssumption _)
  have src := Proof.conjLeft data
  have page := Stay.saved (PRA.under Q (PRA.under P sync)) (PRA.under Q (PRA.under P board))
    (Color.slotMem src)
  exact Entries.build (.impIntro (encode (.impIntro (.conjIntro (Birth.outputPage _ _ _ src)
    (Body.draw a k E T page (.conjRight data))))))

def trip (a d b v j z : Term n)
    (sync : Proof Δ (.eq (size labels) (Support.clock s))) (board : Proof Δ (Color.Checked.state s))
    (old : Proof Δ (valid labels tape N p s log)) :
    Proof Δ (valid labels tape N p (result s a d b v j z) log) := by
  let cfg := params labels tape N p (result s a d b v j z) log
  let i := Inputs.witness (Entries.step inspect) (size tape) (pair tape cfg)
  let P := Inputs.inRange tape i
  let Q := nonzeroTerm (Env.get tape i)
  have hit := Inputs.available (Δ := P :: Δ) (g := tape) (i := i) assumeEq
  have data := Proof.impElim (PRA.under Q (decode (Entries.get (PRA.under P old) hit))) (branchAssumption _)
  have src := Proof.conjLeft data
  have page := Stay.saved (PRA.under Q (PRA.under P sync)) (PRA.under Q (PRA.under P board))
    (Color.slotMem src)
  exact Entries.build (.impIntro (encode (.impIntro (.conjIntro
    ((mapTwo Lists.lookup (pairFields.left _ _) (.refl _)).eqTrans src)
    (Body.trip _ _ _ _ _ _ page (.conjRight data))))))

end Seal.Records
end Ledger
end Depth
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
