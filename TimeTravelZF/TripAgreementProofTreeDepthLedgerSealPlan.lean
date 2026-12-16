import TimeTravelZF.TripAgreementProofTreeDepthLedgerSealPaidLeft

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
namespace Seal.LeftPlan
open Support.Check (rep)
open Support.Check.Scope (bodyOf)
open Support.Check.Origin (insMatrix leftHole Side)
open Annotation (origin)
variable {arg out tape bound e : Term n}

def sealOf (x : Term n) := lhs (rhs x)
def denyOf (x : Term n) := rhs (rhs x)
def len (s e : Term n) := Term.binary markWidth s (fst (rhs e))
def moves (w e : Term n) := push (Match.leftMove (rep w) e) .zero
def payload (s x : Term n) := Term.binary sendCode (denyOf x) (len s (sealOf x))
def request (s w x : Term n) :=
  pair (moves w (sealOf x)) (pair (payload s x) (Records.savedArg (sealOf x)))

def plan (N g s w x xs : Term n) :
    Proof Δ (.eq (.ternary ReturnPlan.leftPlan N (pair g s) (pair w (push x xs)))
      (request s w x)) := by
  let ys := input N (pair g s) (pair w (push x xs))
  have b : Proof Δ (.eq (.app (.proj 1) ys) (pair g s)) := .equation (.proj 1 ys)
  have c : Proof Δ (.eq (.app (.proj 2) ys) (pair w (push x xs))) := .equation (.proj 2 ys)
  have first := (binaryComp objectAt _ _ ys (firstField c) (numeralEquation ys 0)).eqTrans
    ((Env.objectEq _ _).eqTrans (Row.headSlot _))
  have inc := (binaryComp .add _ _ ys first (numeralEquation ys 1)).eqTrans
    ((addSucc _ .zero).eqTrans (mapOne .succ (addZero _)))
  have head := (unaryComp .leftCode _ ys (unaryComp .pred _ ys (secondField c))).eqTrans (headEq _ _)
  have both := unaryComp .rightCode _ ys (unaryComp .pred _ ys
    (unaryComp .rightCode _ ys (unaryComp .rightCode _ ys (unaryComp .pred _ ys head))))
  have data := unaryComp .rightCode _ ys (unaryComp .pred _ ys (unaryComp .leftCode _ ys both))
  have rest := unaryComp .rightCode _ ys data
  have t := unaryComp .leftCode _ ys rest
  have saved := unaryComp .rightCode _ ys (unaryComp .rightCode _ ys rest)
  have trip := fixedEq 1 (binaryComp .pairCode _ _ ys first (binaryComp .pairCode _ _ ys inc
    (binaryComp .pairCode _ _ ys (unaryComp .leftCode _ ys data)
      (binaryComp .pairCode _ _ ys t (unaryComp .leftCode _ ys saved)))))
  have width := binaryComp markWidth _ _ ys (secondField b) t
  have sent := binaryComp sendCode _ _ ys (unaryComp .rightCode _ ys both) width
  exact binaryComp .pairCode _ _ ys (binaryComp .nodeCode _ _ ys trip (numeralEquation ys 0))
    (binaryComp .pairCode _ _ ys sent (unaryComp .rightCode _ ys saved))

def control (w x xs : Term n) := pair .zero (pair w (push x xs))

def execute (N p g s w x xs : Term n) :
    Proof Δ (.eq (.ternary (specialProgram ReturnPlan.leftPlan) N p
        (Anchor.packed g s (control w x xs)))
      (.ternary afterCode N (pair p (.unary .succ s)) (request s w x))) := by
  let ys := input N p (Anchor.packed g s (control w x xs))
  have a : Proof Δ (.eq (.app (.proj 0) ys) N) := .equation (.proj 0 ys)
  have b : Proof Δ (.eq (.app (.proj 1) ys) p) := .equation (.proj 1 ys)
  have c : Proof Δ (.eq (.app (.proj 2) ys) (Anchor.packed g s (control w x xs))) :=
    .equation (.proj 2 ys)
  have board := firstField (secondField c)
  have data := secondField (secondField (secondField c))
  have env := binaryComp .pairCode _ _ ys (firstField c) (Travel.value board)
  have act := (ternaryComp ReturnPlan.leftPlan _ _ _ ys a env data).eqTrans (plan _ _ _ _ _ _)
  exact ternaryComp afterCode _ _ _ ys a (binaryComp .pairCode _ _ ys b board) act

end Seal.LeftPlan
end Ledger
end Depth
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
