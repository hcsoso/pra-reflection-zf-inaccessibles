import TimeTravelZF.TripAgreementProofTreeDepthLedgerSealBackPlan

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

def batch (q a : Term n) := push (Birth.action a (.numeral 2)) (push (move q) .zero)
def shift (q : Term n) := plus q (.numeral 2)
def yes (q x : Term n) := Term.binary sendCode (lhs (rhs (rhs x))) (shift q)
def no (q x : Term n) := Term.binary sendCode (rhs (rhs (rhs x))) (shift q)
def locate (q x : Term n) := plus (shift q) (lhs x)

def request (s q a x : Term n) :=
  pair (batch q a) (pair (no q x) (issuedCode s (locate q x) q (yes q x)))

def sealReply (s q a x : Term n) :
    Proof Δ (.eq (.ternary ReturnPlan.sealReply q (count s) (pair a x)) (request s q a x)) := by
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
  have shifted := binaryComp .add _ _ ys off (unaryComp .leftCode _ ys data)
  have pos := binaryComp sendCode _ _ ys (unaryComp .leftCode _ ys both) off
  have neg := binaryComp sendCode _ _ ys (unaryComp .rightCode _ ys both) off
  have code := binaryComp .pairCode _ _ ys shifted (binaryComp .pairCode _ _ ys i pos)
  have two := binaryComp .add _ _ ys j (numeralEquation ys 2)
  have three := (binaryComp .add _ _ ys j (numeralEquation ys 3)).eqTrans (addSucc _ (.numeral 2))
  have mark := fixedEq 5 (binaryComp .pairCode _ _ ys two (binaryComp .pairCode _ _ ys three code))
  exact binaryComp .pairCode _ _ ys actions (binaryComp .pairCode _ _ ys neg mark)

end Seal.Back
end Ledger
end Depth
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
