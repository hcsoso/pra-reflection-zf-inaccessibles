import TimeTravelZF.TripAgreementProofTreeDepthDiagonal
import TimeTravelZF.TripAgreementProofTreeDepthRowCases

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

open Cert.Vault (fieldsAt supplies graphRead)
namespace Row

def supply (a b : Term n) :=
  tagTerm 10 (joinCode 9 (joinCode 1 .zero (plus a .one)) (joinCode 5 b .zero))

def send25 (a b c ctx w xs : Term n) :
    Proof Δ (supplies rowArgs 25 (pair a (pair b c)) ctx w xs (supply a c)
      (.binary smallerValue (.binary numberAt w c) (Exit.get ctx xs (joinCode 5 b a)))) := by
  let ys := fieldsAt 25 (pair a (pair b c)) ctx w xs
  have op : Proof Δ (.eq (.app (.proj 0) ys) (tagTerm 25 (pair a (pair b c)))) := .equation (.proj 0 ys)
  have tag := (firstEq op).eqTrans (headEq _ _)
  have data := (moreEq op).eqTrans (tailEq _ _)
  have x := firstField data
  have y := firstField (secondField data)
  have t := secondField (secondField data)
  have z := numeralEquation (Δ := Δ) ys 0
  have key := fixedEq 1 (binaryComp .pairCode _ _ ys z
    (binaryComp .add _ _ ys x (numeralEquation ys 1)))
  have row := fixedEq 5 (binaryComp .pairCode _ _ ys t z)
  have fr : Proof Δ (.eq (.app (.proj 2) ys) (pair w xs)) := .equation (.proj 2 ys)
  exact skipLt 23 2 _ tag (skipLt 25 0 _ tag (binaryComp .pairCode _ _ ys
    (graphRead (.equation (.proj 1 ys)) fr
      (fixedEq 8 (fixedEq 10 (fixedEq 9 (binaryComp .pairCode _ _ ys key row)))))
    (binaryComp smallerValue _ _ ys (binaryComp numberAt _ _ ys (firstField fr) t)
      (graphRead (.equation (.proj 1 ys)) fr (fixedEq 5 (binaryComp .pairCode _ _ ys y x))))))

def smallerEq (k x : Term n) :
    Proof Δ (.eq (.binary smallerValue k x)
      (tagTerm 3 (pair (selected k x)
        (evidencePair (tagTerm 1 (retained k x)) (tagTerm 1 (suffix k x)))))) := by
  let ys : Fin 2 → Term n := Fin.cases k (Fin.cases x Fin.elim0)
  have e : Proof Δ (.eq (.app (.proj 1) ys) x) := .equation (.proj 1 ys)
  have t := moreEq (moreEq e)
  have offset := unaryComp .pred _ ys (binaryComp .sub _ (.proj 0) ys
    (unaryComp Lists.size _ ys t) (.equation (.proj 0 ys)))
  have sub := binaryComp Lists.drop _ _ ys offset t
  have full := fixedEq 1 (binaryComp .nodeCode _ _ ys (firstEq (moreEq e)) sub)
  exact fixedEq 3 (binaryComp .pairCode _ _ ys (firstEq sub)
    (fixedEq 2 (binaryComp .pairCode _ _ ys full (fixedEq 1 sub))))

def smallerTree (w a b k x : Term n) :=
  let y := selected k x
  let v := Env.extended false w y
  let f := joinCode 1 .zero (plus a .one)
  let h := joinCode 5 b .zero
  let l := tagTerm 1 (retained k x)
  let r := tagTerm 1 (suffix k x)
  let arg := tagTerm 3 (pair y (evidencePair l r))
  node (header (supply a b) arg w .zero)
    (pairProof v f h l r (atom v f l) (atom v h r)) .zero

def smallerValid (k : Term n) (refl : Diagonal Δ s) (live : Proof Δ (Env.live (count s) (tl x))) :
    Proof Δ (Context.usable N p s log w (supply a b) (.binary smallerValue k x)
      (smallerTree w a b k x)) :=
  Context.useExact (relabel (.refl _) (.refl _) (smallerEq k x).symmEq
    (packObject .zero .zero (refl (selectedBound k live))
      (combine .zero (positiveLeaf (q := 1) (by decide)) (positiveLeaf (q := 5) (by decide)))))
end Row

def Running.rowUp (old : Running Δ driver gate p i g s (Funding.terminal 25 (pair a (pair b c)) ctx)
    ctx pc w xs log stack trees ann refs ms cs)
    (denied : Proof Δ (mem ctx (neg (Row.supply a c))))
    (refl : Diagonal Δ s)
    (live : Proof Δ (Env.live (count s) (tl (Exit.get ctx xs (joinCode 5 b a))))) :
    let k := Term.binary numberAt w c
    let v := Exit.get ctx xs (joinCode 5 b a)
    Arrival Δ driver gate p i g s log stack trees ctx ann refs cs (Row.supply a c)
      (.binary smallerValue k v) (Row.smallerTree w a c k v) :=
  old.direct (Row.dispatch _ _ _ _ _ _ _ _ _ (Or.inr (Or.inr rfl))) (Row.send25 a b c ctx w xs)
    denied (Row.smallerValid _ refl live)
end Depth
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
