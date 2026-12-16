import TimeTravelZF.TripAgreementProofTreeDepthLedgerBlock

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

namespace Block
def issued (N x k : Term n) (sync : Proof Δ (.eq (size labels) (Support.clock s))) :
    let l := Term.unary .succ k
    Proof Δ (valid (supplyLabels labels l) (output N s x l) (count s) k) := by
  refine Inputs.certify (.impIntro (give (.conjIntro ?_ (allRows _ _ (PRA.under _ sync) assumeEq))))
  exact extendBound (fitOfGap (outputCount _ _ _ _).symmEq) (Grid.offset _ assumeEq)

def extend (E : Extends labels next) (h : Proof Δ (valid labels s a k)) :
    Proof Δ (valid next s a k) := by
  let i := Inputs.witness test (.unary .succ k) (config next s a)
  let P := Internal.lower (.unary .succ k) (.unary .succ i)
  have old := read (PRA.under P h) (TreeScan.Inst.strip (x := k) (y := i) assumeEq)
  exact Inputs.certify (.impIntro (give (.conjIntro (.conjLeft old) (extendTag E (.conjRight old)))))

def advance (N x l : Term n) (h : Proof Δ (valid labels s a k)) :
    Proof Δ (valid labels (output N s x l) a k) := by
  let i := Inputs.witness test (.unary .succ k) (config labels (output N s x l) a)
  let P := Internal.lower (.unary .succ k) (.unary .succ i)
  have old := read (PRA.under P h) (TreeScan.Inst.strip (x := k) (y := i) assumeEq)
  exact Inputs.certify (.impIntro (give (.conjIntro (Birth.outputBase _ _ _ (.conjLeft old))
    (moveTag (draw _ _ _ (.conjLeft old)) (.conjRight old)))))

def paste (b d u v j z : Term n) (h : Proof Δ (valid labels s a k)) :
    Proof Δ (valid labels (result s b d u v j z) (plus (width u) a) k) := by
  let t := result s b d u v j z
  let i := Inputs.witness test (.unary .succ k) (config labels t (plus (width u) a))
  let P := Internal.lower (.unary .succ k) (.unary .succ i)
  have old := read (PRA.under P h) (TreeScan.Inst.strip (x := k) (y := i) assumeEq)
  have pos := (addAssoc (Δ := P :: Δ) (width u) a i).symmEq
  have moved := moveTag (trip b d u v j z (.conjLeft old)) (.conjRight old)
  exact Inputs.certify (.impIntro (give (.conjIntro
    (replaceBound (countTrip _ _ _ _ _ _ _).symmEq (mapOne .succ pos) (Grid.offset _ (.conjLeft old)))
    (reindexTag pos moved))))

def restore (b d v j z : Term n) (h : Proof Δ (valid labels (view s u) a k)) :
    Proof Δ (valid labels (result s b d u v j z) a k) := by
  let t := result s b d u v j z
  let i := Inputs.witness test (.unary .succ k) (config labels t a)
  let P := Internal.lower (.unary .succ k) (.unary .succ i)
  have old := read (PRA.under P h) (TreeScan.Inst.strip (x := k) (y := i) assumeEq)
  have len := mapOne Lists.size (Archive.points (Δ := P :: Δ) s u)
  exact Inputs.certify (.impIntro (give (.conjIntro
    (replaceBound (countTrip _ _ _ _ _ _ _).symmEq (.refl _)
      (oldBound s (replaceBound len (.refl _) (Proof.conjLeft old))))
    (moveTag (thaw _ _ _ _ _ (.conjLeft old)) (.conjRight old)))))
end Block
end Ledger
end Depth
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
