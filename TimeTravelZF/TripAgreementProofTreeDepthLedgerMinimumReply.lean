import TimeTravelZF.TripAgreementProofTreeDepthLedgerMinimumOffer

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

namespace Minimum

def replyEq (N history w x xs : Term n) :
    let i := lhs x
    let b := rhs (rhs x)
    Proof Δ (.eq (.ternary ReturnPlan.minimumReply N history (pair w (push x xs)))
      (pair .zero (pair (hd xs) (argument i b (Env.get xs (.unary .succ i)))))) := by
  let ts : Fin 3 → Term n := Fin.cases N (Fin.cases history (Fin.cases (pair w (push x xs)) Fin.elim0))
  have e : Proof Δ (.eq (.app (.proj 2) ts) (pair w (push x xs))) := .equation (.proj 2 ts)
  have slots := (unaryComp .rightCode _ ts e).eqTrans (pairFields.right _ _)
  have first := (unaryComp .leftCode _ ts (unaryComp .pred _ ts slots)).eqTrans (headEq _ _)
  have deps := (unaryComp .rightCode _ ts (unaryComp .pred _ ts slots)).eqTrans (tailEq _ _)
  have body := unaryComp .rightCode _ ts (unaryComp .pred _ ts first)
  have j := unaryComp .leftCode _ ts body
  have rest := unaryComp .rightCode _ ts body
  have yes := unaryComp .rightCode _ ts (unaryComp .rightCode _ ts (unaryComp .pred _ ts rest))
  exact binaryComp .pairCode _ _ ts (numeralEquation ts 0)
    ((ternaryComp ReturnPlan.selectPlan _ _ _ ts deps j yes).eqTrans (selectEq _ _ _))

def rejectZero (A : F) (h : Proof Δ (checked labels N p s log (frame w .zero) (question A) x c)) :
    Proof Δ R :=
  .absurd (.impElim (.succNotZero _) (withinZero (.conjLeft (descend A h))))

def select (A : F) (xs : Term n)
    (h : Proof Δ (checked labels N p s log (frame w j) (question A) x c))
    (slot : Proof Δ (Internal.lower j (.unary .succ (lhs x))) →
      Proof Δ (checked labels N p s log (frame w (lhs x)) (neg (question A))
        (Env.get xs (.unary .succ (lhs x))) d)) :
    let i := lhs x
    let b := rhs (rhs x)
    let no := Env.get xs (.unary .succ i)
    Proof Δ (checked labels N p s log w (goal A) (argument i b no)
      (offerTree A w i b no (answer A w x c) d)) := by
  have result := descend A h
  exact offer A (.conjRight result) (slot (.conjLeft result))

def first (A : F) (t : Num) (xs : Term n)
    (h : Proof Δ (checked labels N p s log w (val (form (A.instN t))) x c))
    (slot : Proof Δ (checked labels N p s log (frame w (Truth.value w t)) (neg (question A))
        (Env.get xs (.unary .succ (Truth.value w t))) d)) :
    let i := Truth.value w t
    let no := Env.get xs (.unary .succ i)
    Proof Δ (checked labels N p s log w (goal A) (argument i x no)
      (offerTree A w i x no (NumericLift.rebuild A (frame w i) x c) d)) :=
  offer A (start A t h) slot
end Minimum

end Ledger
end Depth
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
