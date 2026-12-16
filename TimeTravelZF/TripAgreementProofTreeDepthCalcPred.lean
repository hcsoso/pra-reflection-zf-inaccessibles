import TimeTravelZF.TripAgreementProofTreeDepthCalc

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
namespace Calc

def predBody (a : Term n) := joinCode 6 (.unary liftNumber a) nextVar0
def zeroTest (a : Term n) := joinCode 6 a (tagTerm 1 .zero)
def predValue (w a : Term n) := Term.unary .pred (.binary numberAt w a)

def sendZero (ctx xs : Term n) (zero : Proof Δ (.eq (.binary numberAt w a) .zero)) :
    Proof Δ (supplies arithmeticArgs 30 a ctx w xs (zeroTest a) unit) := by
  let ys := fieldsAt 30 a ctx w xs
  have op : Proof Δ (.eq (.app (.proj 0) ys) (tagTerm 30 a)) := .equation (.proj 0 ys)
  have tag := (firstEq op).eqTrans (headEq _ _)
  have data := (moreEq op).eqTrans (tailEq _ _)
  have fr : Proof Δ (.eq (.app (.proj 2) ys) (pair w xs)) := .equation (.proj 2 ys)
  have val := binaryComp numberAt _ _ ys (firstField fr) data
  have z := numeralEquation (Δ := Δ) ys 0
  exact skipLt 29 1 _ tag (skipLt 30 0 _ tag (takeLt 30 _ tag
    (takeZero _ _ _ ys (val.eqTrans zero) (binaryComp .pairCode _ _ ys
      (graphRead (.equation (.proj 1 ys)) fr (fixedEq 8 (fixedEq 6
        (binaryComp .pairCode _ _ ys data (fixedEq 1 z)))))
      (fixedEq 0 z)))))

def sendPred (ctx xs : Term n) (nz : Proof Δ (nonzeroTerm (.binary numberAt w a))) :
    Proof Δ (supplies arithmeticArgs 30 a ctx w xs (tagTerm 11 (predBody a))
      (witness (predValue w a))) := by
  let ys := fieldsAt 30 a ctx w xs
  have op : Proof Δ (.eq (.app (.proj 0) ys) (tagTerm 30 a)) := .equation (.proj 0 ys)
  have tag := (firstEq op).eqTrans (headEq _ _)
  have data := (moreEq op).eqTrans (tailEq _ _)
  have fr : Proof Δ (.eq (.app (.proj 2) ys) (pair w xs)) := .equation (.proj 2 ys)
  have val := binaryComp numberAt _ _ ys (firstField fr) data
  have z := fixedEq 0 (numeralEquation (Δ := Δ) ys 0)
  exact skipLt 29 1 _ tag (skipLt 30 0 _ tag (takeLt 30 _ tag
    (takeSucc _ _ _ ys (val.eqTrans (.impElim (zeroCases _) nz)) (binaryComp .pairCode _ _ ys
      (graphRead (.equation (.proj 1 ys)) fr (fixedEq 8 (fixedEq 11 (fixedEq 6
        (binaryComp .pairCode _ _ ys (unaryComp liftNumber _ ys data) (fixedEq 2 z))))))
      (fixedEq 4 (binaryComp .pairCode _ _ ys (unaryComp .pred _ ys val) z))))))

def tree (y f k : Term n) :=
  node (Cert.header (tagTerm 11 (tagTerm 6 f)) (witness k) y .zero)
    (atom (Env.extended true y k) (tagTerm 6 f) unit) .zero

def treeValid (k : Term n) :
    Proof Δ (Context.usable N p s log w (tagTerm 11 (tagTerm 6 f))
      (witness k) (tree w f k)) :=
  Context.useExact (packNumber .zero .zero (Row.positiveLeaf (by decide)))

def treeOk (k : Term n) : Proof Δ (Inspect.ok s (tree w f k)) :=
  Inspect.number (Inspect.leaf (by decide)
    (Atomic.other (by decide) (by decide) (by decide) (by decide)))

def plain {q : Nat} (lt : q < 8) :
    Proof Δ (Context.usable N p s log w (tagTerm q f) x (atom w (tagTerm q f) x)) :=
  Context.useExact (Row.positiveLeaf lt)
end Calc
end Depth
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
