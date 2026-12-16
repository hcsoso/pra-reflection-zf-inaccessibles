import TimeTravelZF.TripAgreementProofTreeDepthLedgerTriggerBatch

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
open Support (clock)
open Support.Check.Origin (stampAt insertionTape collectionTape leftHole rightHole colHole)

variable {ys : Fin 3 → Term n}
def attach {key : Program 1} {batch : Program 3}
    (h : Multi.Info Δ ys x u d ctx w xs)
    (sel : Proof Δ (Exit.selected ctx xs (neg (.unary key d)) y))
    (e : Proof Δ (.eq (.app batch ys) (pair a b))) :
    Proof Δ (.eq (.app (TriggerPlan.attach key batch) ys) (pair a (pair y b))) :=
  binaryComp .pairCode _ _ ys (firstField e) (binaryComp .pairCode _ _ ys
    (h.read (fixedEq 8 (unaryComp key _ ys h.body)) sel) (secondField e))

def insertData (s w c : Term n) := pair (recordAt w (count s) (clock s) c 3 1 4)
    (recordAt w (count s) (clock s) c 4 1 8)
def collectData (s w a c : Term n) := recordAt w (count s) (clock s) (pair a c) 5 5 8

def insertPlan (h : Multi.Info Δ ys x (dims s) (pair i (pair b c)) ctx w xs)
    (sel : Proof Δ (Exit.selected ctx xs (neg (.unary TriggerKeys.insertKey (pair i (pair b c)))) y)) :
    Proof Δ (.eq (.app TriggerPlan.insertPlan ys)
      (pair (insertMoves (Facts.pt w i) x .zero) (pair y (insertArg (count s) (insertData s w c))))) := by
  have base := (binaryComp objectAt _ _ ys h.frame (firstField h.body)).eqTrans (Env.objectEq _ _)
  have saved := (ternaryComp TriggerRecord.insertion _ _ _ ys h.frame h.width
    (secondField (secondField h.body))).eqTrans (insertionEq _ _ _ _)
  exact attach h sel ((ternaryComp TriggerRecord.insertionBatch _ _ _ ys
    (binaryComp .pairCode _ _ ys base h.base) (firstField h.width) saved).eqTrans (insertionBatch _ _ _ _))

def collectPlan (h : Multi.Info Δ ys x (dims s) (pair a c) ctx w xs)
    (sel : Proof Δ (Exit.selected ctx xs (neg (.unary TriggerKeys.collectKey (pair a c))) y)) :
    Proof Δ (.eq (.app TriggerPlan.collectPlan ys)
      (pair (collectMoves x .zero) (pair y (collectArg (count s) (collectData s w a c))))) := by
  have saved := (ternaryComp TriggerRecord.collection _ _ _ ys h.frame h.width h.body).eqTrans
    (collectionEq _ _ _ _)
  exact attach h sel ((ternaryComp TriggerRecord.collectionBatch _ _ _ ys h.base
    (firstField h.width) saved).eqTrans (collectionBatch _ _ _))

def dimensions (s : Term n) :
    Proof Δ (.eq (.unary TriggerRecord.dimensions s) (dims s)) := by
  let vs : Fin 1 → Term n := Fin.cases s Fin.elim0
  exact binaryComp .pairCode _ _ vs (Anchor.widthEq s) (unaryComp Lists.size _ vs (.refl _))

end TriggerDraw

end Ledger
end Depth
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
