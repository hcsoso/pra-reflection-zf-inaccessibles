import TimeTravelZF.TripAgreementProofTreeDepthLedgerSetScope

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

namespace TriggerDraw
open Support.Check.Origin (leftHole rightHole colHole)
open Cert.Vault.Correspondence (agreement)

def insertCallers (x y log p : Term n)
    (early : Proof Δ (Env.live (count s) (Env.obj w)))
    (live : Proof Δ (Store.live s w))
    (bound : Proof Δ (validAt (count (inserted N s x y)) (plus (count s) .one)))
    (diag : Diagonal Δ (inserted N s x y))
    (paid : Proof Δ (Internal.lower N (required (insertTarget i b c))))
    (sc : Proof Δ (fitsAt (.unary .succ (size (Env.obj w))) c))
    (l : Proof Δ (agreement (leftFrame s w c) (insertFrame s w) (leftHole c) (leftHole c)))
    (r : Proof Δ (agreement (rightFrame s w c) (insertFrame s w) (rightHole c) (rightHole c))) :
    Proof Δ (insertCalls N p s x y log w c) := by
  have old := Store.liveDraw N y (.numeral 2)
    (Store.liveDraw N y (.numeral 2) (Store.liveDraw N x (.numeral 2) live))
  have walks := insertedBindings _ sc (Store.liveObject old (diag bound))
  have holds := Track.insertion x y w p log early paid
  have e := insertionEq (Δ := Δ) w (count s) (Support.clock s) c
  have L := (mapOne .leftCode e).eqTrans (pairFields.left _ _)
  have R := (mapOne .rightCode e).eqTrans (pairFields.right _ _)
  exact .conjIntro (makeCaller L.symmEq (.conjLeft holds) (frameObjects w s c 3 1) l (.conjLeft walks))
    (makeCaller R.symmEq (.conjRight holds) (frameObjects w s c 4 1) r (.conjRight walks))

def collectionCaller (x log p : Term n)
    (early : Proof Δ (Env.live (count s) (Env.obj w)))
    (live : Proof Δ (Store.live s w))
    (diag : Diagonal Δ (collected N s x))
    (paid : Proof Δ (Internal.lower N (required (collectTarget a c))))
    (idx : Proof Δ (Inputs.inRange (Env.obj w) a))
    (sc : Proof Δ (fitsAt (.unary .succ (.unary .succ (size (Env.obj w)))) c))
    (num : Proof Δ (agreement (collectionFrame s w a c) (collectFrame s w)
      (colHole a c) (colHole a c))) :
    Proof Δ (collectCall N p s x log w a c) := by
  have old := Store.liveDraw N x (.numeral 2) (Store.liveDraw N x (.numeral 4) live)
  have walk := collectedBindings _ idx sc (Store.liveObject old (diag (collectPosition N s x)))
  have eq := collectionEq (Δ := Δ) w (count s) (Support.clock s) (pair a c)
  exact makeCaller eq.symmEq (Track.collection x w p log early paid)
    (frameObjects w s (pair a c) 5 5) num walk

end TriggerDraw
end Ledger
end Depth
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
