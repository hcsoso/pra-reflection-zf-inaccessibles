import TimeTravelZF.TripAgreementProofTreeGuardRead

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

def dispatch {op : Nat} (N p g s pc w xs ctx d : Term n) (lo : 27 ≤ op) :
    let ys := Multi.pr N p g s (Multi.leaf op d ctx pc w xs)
    Proof Δ (.eq (.app Numeric.execute ys) (.app (leafCode arithmeticArgs) ys)) := by
  let ys := Multi.pr N p g s (Multi.leaf op d ctx pc w xs)
  have h := Multi.route (Δ := Δ) N p g s .zero op d ctx .zero .zero pc w xs
  have tag (j : Nat) (lt : j ≤ op) :
      Proof Δ (.eq (.app Multi.codeP ys) (.numeral (j + (op-j)))) := by
    rw [show j + (op-j) = op by omega]
    exact h.op
  exact takeSucc _ _ _ ys (Proof.impElim (zeroCases _) h.head)
    (skipLt 10 _ _ (tag 10 (by omega)) (skipLt 17 _ _ (tag 17 (by omega))
      (skipLt 22 _ _ (tag 22 (by omega)) (skipLt 23 _ _ (tag 23 (by omega))
        (skipLt 24 _ _ (tag 24 (by omega)) (skipLt 26 _ _ (tag 26 (by omega))
          (skipLt 27 _ _ (tag 27 lo) (.refl _))))))))

def unit : Term n := tagTerm 0 .zero
def witness (k : Term n) := tagTerm 4 (pair k unit)
def nextVar0 : Term n := tagTerm 2 (tagTerm 0 .zero)
def gapBody (a b : Term n) :=
  joinCode 6 (joinCode 3 (.unary liftNumber a) nextVar0) (.unary liftNumber b)
def difference (w a b : Term n) :=
  Term.unary .pred (.binary .sub (.binary numberAt w b) (.binary numberAt w a))

def send27 (a b ctx w xs : Term n) :
    Proof Δ (supplies arithmeticArgs 27 (pair a b) ctx w xs (joinCode 6 a b) unit) := by
  let ys := fieldsAt 27 (pair a b) ctx w xs
  have op : Proof Δ (.eq (.app (.proj 0) ys) (tagTerm 27 (pair a b))) := .equation (.proj 0 ys)
  have tag := (firstEq op).eqTrans (headEq _ _)
  have data := (moreEq op).eqTrans (tailEq _ _)
  exact underLimit 29 (by decide) _ tag (binaryComp .pairCode _ _ ys
    (graphRead (.equation (.proj 1 ys)) (.equation (.proj 2 ys)) (fixedEq 8 (fixedEq 6 data)))
    (fixedEq 0 (numeralEquation ys 0)))

def send29 (a b c ctx w xs : Term n) :
    Proof Δ (supplies arithmeticArgs 29 (pair a (pair b c)) ctx w xs (joinCode 5 b c)
      (Exit.get ctx xs (joinCode 5 a c))) := by
  let ys := fieldsAt 29 (pair a (pair b c)) ctx w xs
  have op : Proof Δ (.eq (.app (.proj 0) ys) (tagTerm 29 (pair a (pair b c)))) := .equation (.proj 0 ys)
  have tag := (firstEq op).eqTrans (headEq _ _)
  have data := (moreEq op).eqTrans (tailEq _ _)
  have rest := secondField data
  exact skipLt 29 0 _ tag (takeLt 29 _ tag (binaryComp .pairCode _ _ ys
    (graphRead (.equation (.proj 1 ys)) (.equation (.proj 2 ys)) (fixedEq 8 (fixedEq 5 rest)))
    (graphRead (.equation (.proj 1 ys)) (.equation (.proj 2 ys))
      (fixedEq 5 (binaryComp .pairCode _ _ ys (firstField data) (secondField rest))))))

def send31 (a b ctx w xs : Term n) :
    Proof Δ (supplies arithmeticArgs 31 (pair a b) ctx w xs (tagTerm 11 (gapBody a b))
      (witness (difference w a b))) := by
  let ys := fieldsAt 31 (pair a b) ctx w xs
  have op : Proof Δ (.eq (.app (.proj 0) ys) (tagTerm 31 (pair a b))) := .equation (.proj 0 ys)
  have tag := (firstEq op).eqTrans (headEq _ _)
  have data := (moreEq op).eqTrans (tailEq _ _)
  have fr : Proof Δ (.eq (.app (.proj 2) ys) (pair w xs)) := .equation (.proj 2 ys)
  have z := fixedEq 0 (numeralEquation (Δ := Δ) ys 0)
  have sum := fixedEq 3 (binaryComp .pairCode _ _ ys
    (unaryComp liftNumber _ ys (firstField data)) (fixedEq 2 z))
  have diff := unaryComp .pred _ ys (binaryComp .sub _ _ ys
    (binaryComp numberAt _ _ ys (firstField fr) (secondField data))
    (binaryComp numberAt _ _ ys (firstField fr) (firstField data)))
  exact skipLt 29 2 _ tag (skipLt 30 1 _ tag (skipLt 31 0 _ tag (takeLt 31 _ tag
    (binaryComp .pairCode _ _ ys
      (graphRead (.equation (.proj 1 ys)) fr (fixedEq 8 (fixedEq 11 (fixedEq 6
        (binaryComp .pairCode _ _ ys sum (unaryComp liftNumber _ ys (secondField data)))))))
      (fixedEq 4 (binaryComp .pairCode _ _ ys diff z))))))

def send32 (a b ctx w xs : Term n) :
    Proof Δ (supplies arithmeticArgs 32 (pair a b) ctx w xs (joinCode 7 a b) unit) := by
  let ys := fieldsAt 32 (pair a b) ctx w xs
  have op : Proof Δ (.eq (.app (.proj 0) ys) (tagTerm 32 (pair a b))) := .equation (.proj 0 ys)
  have tag := (firstEq op).eqTrans (headEq _ _)
  have data := (moreEq op).eqTrans (tailEq _ _)
  exact skipLt 29 3 _ tag (skipLt 30 2 _ tag (skipLt 31 1 _ tag (skipLt 32 0 _ tag
    (binaryComp .pairCode _ _ ys
      (graphRead (.equation (.proj 1 ys)) (.equation (.proj 2 ys)) (fixedEq 8 (fixedEq 7 data)))
      (fixedEq 0 (numeralEquation ys 0))))))
end Calc
end Depth
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
