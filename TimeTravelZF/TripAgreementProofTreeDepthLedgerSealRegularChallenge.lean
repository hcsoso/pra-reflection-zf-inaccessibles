import TimeTravelZF.TripAgreementProofTreeDepthLedgerSealRegularOverlap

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

namespace Seal.Regular
open TriggerDraw

open Annotation (origin counter)
open Cert (sent)
variable {arg out tape : Term n}

def checkedRow (row : Proof Δ (.eq (.unary Gate.code (Links.target t r)) .one)) :
    Proof Δ (Gate.matchesRow (sourceF r) (Annotation.frame t) (Links.context r)
      (Annotation.page t) (Annotation.pivot t)) :=
  Gate.read (k := Links.number r) (j := origin t) (pc := counter t) (l := Annotation.left t)
    (xs := Annotation.deps t) (ann := notes r) (refs := children r) row

def challenge (old : SpecialReturn Δ driver gate p i g s log stack trees t r arg out)
    (complete : Proof Δ (Full.completeAt labels tape ((source driver).budget p) p s log stack trees t r arg out))
    (row : Proof Δ (.eq (.unary Gate.code (Links.target t r)) .one)) :
    let w := Annotation.frame t
    let b := Mixed.boardFor s t
    let x := sent (origin t) arg
    Proof Δ (.conj (boundedEdge b (lhs x) (Gate.firstRep w)) (boundedEdge b (lhs x) (Gate.secondRep w))) := by
  have check := checkedRow row
  have shape := (Proof.conjLeft check).eqTrans questionEq
  have head := SetLog.incoming old.back.data (.conjLeft (.conjLeft complete)) shape
  have eq : Proof Δ (.eq (Mixed.frameFor t) (Annotation.frame t)) := Mixed.selectZero _ _ old.zero
  have reps := (Proof.conjLeft (Proof.conjLeft head)).symmEq.eqTrans (mapOne .leftCode (mapOne bindings eq))
  have pairEq := Proof.conjLeft (Env.unpack (Proof.conjLeft (Proof.conjRight check)))
  exact edges (reps.eqTrans pairEq) (.conjRight head)

end Seal.Regular
end Ledger
end Depth
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
