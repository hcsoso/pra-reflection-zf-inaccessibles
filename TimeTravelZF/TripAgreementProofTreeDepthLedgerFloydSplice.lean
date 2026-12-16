import TimeTravelZF.TripAgreementProofTreeDepthLedgerFloydRead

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

namespace Floyd

def carry (l : Proof Δ (validAt d a)) (r : Proof Δ (validAt d c))
    (h : Proof Δ (link (Grid.stages d g k) a c)) :
    Proof Δ (link (Grid.stages d g (.unary .succ k)) a c) :=
  changeMem (Grid.advance _ _ _) (Grid.edge l r (Grid.retained h k))

def bridge (l : Proof Δ (validAt d a)) (r : Proof Δ (validAt d c))
    (x : Proof Δ (link (Grid.stages d g k) a k)) (y : Proof Δ (link (Grid.stages d g k) k c)) :
    Proof Δ (link (Grid.stages d g (.unary .succ k)) a c) :=
  changeMem (Grid.advance _ _ _) (Grid.edge l r (Agreement.connect x y))

def atPivot (l : Proof Δ (validAt d a)) (r : Proof Δ (validAt d c))
    (x : Proof Δ (link (Grid.stages d g (.unary .succ k)) a k))
    (y : Proof Δ (link (Grid.stages d g (.unary .succ k)) k c)) :
    Proof Δ (link (Grid.stages d g (.unary .succ k)) a c) := by
  have left : Proof Δ (link (Grid.stages d g k) a k) :=
    casesOf (expand x) assumeEq (.conjLeft (branchAssumption _))
  have right : Proof Δ (link (Grid.stages d g k) k c) :=
    casesOf (expand y) assumeEq (.conjRight (branchAssumption _))
  exact bridge l r left right

def earlier (old : Proof Δ (valid d (Grid.stages d g k) k))
    (pivot : Proof Δ (validAt d k))
    (l : Proof Δ (validAt d a)) (m : Proof Δ (validAt d b)) (r : Proof Δ (validAt d c))
    (lt : Proof Δ (validAt k b))
    (x : Proof Δ (link (Grid.stages d g (.unary .succ k)) a b))
    (y : Proof Δ (link (Grid.stages d g (.unary .succ k)) b c)) :
    Proof Δ (link (Grid.stages d g (.unary .succ k)) a c) := by
  let es := Grid.stages d g k
  let P := link es a b
  let Q := link es b c
  let L := Formula.conj (link es a k) (link es k b)
  let H := Formula.conj (link es b k) (link es k c)
  have ac := Proof.impElim (read old l m r) lt
  have ak := Proof.impElim (read old l m pivot) lt
  have kc := Proof.impElim (read old pivot m r) lt
  refine casesOf (expand x) ?_ ?_
  · refine casesOf (PRA.under P (expand y)) ?_ ?_
    · exact carry (PRA.under Q (PRA.under P l)) (PRA.under Q (PRA.under P r))
        (.impElim (PRA.under Q (.impElim (PRA.under P ac) assumeEq)) assumeEq)
    · have h := branchAssumption (Δ := P :: Δ) H
      exact bridge (PRA.under H (PRA.under P l)) (PRA.under H (PRA.under P r))
        (.impElim (PRA.under H (.impElim (PRA.under P ak) assumeEq)) (.conjLeft h)) (.conjRight h)
  · have left := branchAssumption (Δ := Δ) L
    refine casesOf (PRA.under L (expand y)) ?_ ?_
    · exact bridge (PRA.under Q (PRA.under L l)) (PRA.under Q (PRA.under L r))
        (PRA.under Q (.conjLeft left))
        (.impElim (PRA.under Q (.impElim (PRA.under L kc) (.conjRight left))) assumeEq)
    · exact bridge (PRA.under H (PRA.under L l)) (PRA.under H (PRA.under L r))
        (PRA.under H (.conjLeft left)) (.conjRight (branchAssumption H))

end Floyd

end Ledger
end Depth
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
