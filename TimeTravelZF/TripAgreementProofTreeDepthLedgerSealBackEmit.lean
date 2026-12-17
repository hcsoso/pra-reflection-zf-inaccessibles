import TimeTravelZF.TripAgreementProofTreeDepthLedgerSealBackRoute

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

namespace Seal.Back
open Support.Check (rep)
variable {tape arg out : Term n}

open LeftPlan (control)

def execute (reply : Program 3) (p : Term n)
    (run : Proof Δ (.eq (.ternary Batch.runBlock N (.unary .succ s) (push (move (rep w)) .zero))
      (.unary .succ t)))
    (output : Proof Δ (.eq (.ternary reply (rep w) (count t)
      (pair (Anchor.index t (push (move (rep w)) g)) x)) h)) (xs : Term n) :
    Proof Δ (.eq (.ternary (specialProgram (ReturnPlan.backPlan reply)) N p
        (Anchor.packed g s (control w x xs)))
      (.ternary afterCode N (pair p (.unary .succ s)) h)) := by
  let ys := input N p (Anchor.packed g s (control w x xs))
  have a : Proof Δ (.eq (.app (.proj 0) ys) N) := .equation (.proj 0 ys)
  have b : Proof Δ (.eq (.app (.proj 1) ys) p) := .equation (.proj 1 ys)
  have c : Proof Δ (.eq (.app (.proj 2) ys) (Anchor.packed g s (control w x xs))) :=
    .equation (.proj 2 ys)
  have board := firstField (secondField c)
  have data := secondField (secondField (secondField c))
  have env := binaryComp .pairCode _ _ ys (firstField c) (Travel.value board)
  have act := (ternaryComp (ReturnPlan.backPlan reply) _ _ _ ys a env data).eqTrans
    ((plan reply g x xs run).eqTrans output)
  exact ternaryComp afterCode _ _ _ ys a (binaryComp .pairCode _ _ ys b board) act

def emit4 (p g x xs : Term n)
    (nz : Proof Δ (nonzeroTerm (fst w))) (tag : Proof Δ (.eq (hd (fst w)) (.numeral 4)))
    (run : Proof Δ (.eq (.ternary Batch.runBlock N (.unary .succ s) (push (move (rep w)) .zero))
      (.unary .succ t))) :
    Proof Δ (.eq (.ternary emit N p (Anchor.packed g s (control w x xs)))
      (.ternary afterCode N (pair (tableAt p) (.unary .succ s))
        (request t (rep w) (Anchor.index t (push (move (rep w)) g)) x))) :=
  (emitEq compiler Numeric.execute N p _).eqTrans
    ((route4 _ _ _ _ _ _ nz tag).eqTrans
      (execute ReturnPlan.sealReply _ run (sealReply _ _ _ _) xs))

def emit5 (p g x xs : Term n)
    (nz : Proof Δ (nonzeroTerm (fst w))) (tag : Proof Δ (.eq (hd (fst w)) (.numeral 5)))
    (run : Proof Δ (.eq (.ternary Batch.runBlock N (.unary .succ s) (push (move (rep w)) .zero))
      (.unary .succ t))) :
    Proof Δ (.eq (.ternary emit N p (Anchor.packed g s (control w x xs)))
      (.ternary afterCode N (pair (tableAt p) (.unary .succ s))
        (collectRequest t (rep w) (Anchor.index t (push (move (rep w)) g)) x))) :=
  (emitEq compiler Numeric.execute N p _).eqTrans
    ((route5 _ _ _ _ _ _ nz tag).eqTrans
      (execute ReturnPlan.collectionReply _ run (collectionReply _ _ _ _) xs))

end Seal.Back
end Ledger
end Depth
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
