import TimeTravelZF.TripAgreementProofTreeDepthLedgerSealBackSeal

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

def offset (s : Term n) := plus (count s) (.numeral 3)
def cross (s q : Term n) :=
  let i := Term.unary .pred q
  tagTerm 1 (pair i (pair q (pair (plus (count s) (.numeral 2)) (pair (offset s) i))))

def supplied (x : Term n) := lhs (rhs (rhs x))
def collected (s q x : Term n) :=
  let v := plus (shift q) (lhs (supplied x))
  let proof := Term.binary sendCode (rhs (supplied x)) (shift q)
  let member := tagTerm 1 (push (plus (offset s) q) .zero)
  tagTerm 3 (pair v (evidencePair member proof))

def collectRequest (s q a x : Term n) :=
  pair (push (cross s q) (batch q a))
    (pair (.binary sendCode (no q x) (offset s)) (collected s q x))

def collectionReply (s q a x : Term n) :
    Proof Δ (.eq (.ternary ReturnPlan.collectionReply q (count s) (pair a x)) (collectRequest s q a x)) := by
  let ys := input q (count s) (pair a x)
  have i : Proof Δ (.eq (.app (.proj 0) ys) q) := .equation (.proj 0 ys)
  have j : Proof Δ (.eq (.app (.proj 1) ys) (count s)) := .equation (.proj 1 ys)
  have h : Proof Δ (.eq (.app (.proj 2) ys) (pair a x)) := .equation (.proj 2 ys)
  have m := moveEq i
  have draw := fixedEq 0 (binaryComp .pairCode _ _ ys (firstField h) (numeralEquation ys 2))
  have actions := binaryComp .nodeCode _ _ ys draw (binaryComp .nodeCode _ _ ys m (numeralEquation ys 0))
  have data := unaryComp .rightCode _ ys (unaryComp .pred _ ys (secondField h))
  have rest := unaryComp .rightCode _ ys (unaryComp .rightCode _ ys (unaryComp .pred _ ys (unaryComp .rightCode _ ys data)))
  have both := unaryComp .rightCode _ ys (unaryComp .pred _ ys rest)
  have off := binaryComp .add _ _ ys i (numeralEquation ys 2)
  have prev := unaryComp .pred _ ys i
  have two := binaryComp .add _ _ ys j (numeralEquation ys 2)
  have three := binaryComp .add _ _ ys j (numeralEquation ys 3)
  have trip := fixedEq 1 (binaryComp .pairCode _ _ ys prev (binaryComp .pairCode _ _ ys i
    (binaryComp .pairCode _ _ ys two (binaryComp .pairCode _ _ ys three prev))))
  have body := unaryComp .rightCode _ ys (unaryComp .pred _ ys (unaryComp .leftCode _ ys both))
  have shifted := binaryComp .add _ _ ys off (unaryComp .leftCode _ ys body)
  have pos := binaryComp sendCode _ _ ys (unaryComp .rightCode _ ys body) off
  have neg := binaryComp sendCode _ _ ys (unaryComp .rightCode _ ys both) off
  have member := fixedEq 1 (binaryComp .nodeCode _ _ ys (binaryComp .add _ _ ys three i) (numeralEquation ys 0))
  have arg := fixedEq 3 (binaryComp .pairCode _ _ ys shifted (fixedEq 2 (binaryComp .pairCode _ _ ys member pos)))
  exact binaryComp .pairCode _ _ ys (binaryComp .nodeCode _ _ ys trip actions)
    (binaryComp .pairCode _ _ ys (binaryComp sendCode _ _ ys neg three) arg)

end Seal.Back
end Ledger
end Depth
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
