import TimeTravelZF.TripAgreementProofTreeDepthLedgerSealRegularArguments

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

def frame (a x : Term n) := Env.packed .one .zero .zero (pair (push a (push x .zero)) .zero)
def stash (d m : Term n) := push d (push m .zero)
def saved (s a x d m : Term n) :=
  tagTerm 6 (pair (firstRoof s) (pair (plus (firstRoof s) .one) (pair (frame a x) (stash d m))))
def argument (s a x d m : Term n) :=
  tagTerm 3 (pair x (evidencePair m (saved s a x d m)))
def request (g s a x d m : Term n) := pair (moves g s x) (pair d (argument s a x d m))

def budget (s : Term n) :
    Proof Δ (.eq (.unary RegularPlan.budgetP s) (amount s)) := by
  let ys := Exit.env s
  have r : Proof Δ (.eq (.app .rightCode ys) (snd s)) := .refl _
  exact unaryComp .leftCode _ ys (unaryComp .rightCode _ ys (unaryComp .rightCode _ ys r))

def plan (g s a x d m : Term n) :
    Proof Δ (.eq (.ternary RegularPlan.offer (pair (Anchor.index s g) s) (pair a x) (pair d m))
      (request g s a x d m)) := by
  let ys := input (pair (Anchor.index s g) s) (pair a x) (pair d m)
  have p : Proof Δ (.eq (.app (.proj 0) ys) (pair (Anchor.index s g) s)) := .equation (.proj 0 ys)
  have q : Proof Δ (.eq (.app (.proj 1) ys) (pair a x)) := .equation (.proj 1 ys)
  have r : Proof Δ (.eq (.app (.proj 2) ys) (pair d m)) := .equation (.proj 2 ys)
  have z := numeralEquation (Δ := Δ) ys 0
  have u := numeralEquation (Δ := Δ) ys 1
  have v := numeralEquation (Δ := Δ) ys 2
  have b := firstField p
  have k := unaryComp .pred _ ys ((unaryComp RegularPlan.budgetP _ ys (secondField p)).eqTrans (budget s))
  have padsEq := binaryComp RegularPlan.copies _ _ ys k (fixedEq 0 (binaryComp .pairCode _ _ ys b u))
  have actions := binaryComp .nodeCode _ _ ys (fixedEq 0 (binaryComp .pairCode _ _ ys b v))
    (binaryComp .nodeCode _ _ ys (fixedEq 0 (binaryComp .pairCode _ _ ys (secondField q) u)) padsEq)
  have w := (unaryComp boardWidth _ ys (secondField p)).eqTrans (Anchor.widthEq s)
  have len := binaryComp .add _ _ ys w (binaryComp .add _ _ ys k k)
  have y := binaryComp .add _ _ ys (binaryComp .add _ _ ys len v) v
  have obj := binaryComp .nodeCode _ _ ys (firstField q) (binaryComp .nodeCode _ _ ys (secondField q) z)
  have fr := binaryComp .pairCode _ _ ys u (binaryComp .pairCode _ _ ys z
    (binaryComp .pairCode _ _ ys z (binaryComp .pairCode _ _ ys obj z)))
  have deps := binaryComp .nodeCode _ _ ys (firstField r) (binaryComp .nodeCode _ _ ys (secondField r) z)
  have recd := fixedEq 6 (binaryComp .pairCode _ _ ys y (binaryComp .pairCode _ _ ys
    (binaryComp .add _ _ ys y u) (binaryComp .pairCode _ _ ys fr deps)))
  have arg := fixedEq 3 (binaryComp .pairCode _ _ ys (secondField q)
    (fixedEq 2 (binaryComp .pairCode _ _ ys (secondField r) recd)))
  exact binaryComp .pairCode _ _ ys actions (binaryComp .pairCode _ _ ys (firstField r) arg)

def prepare {m : Term n} {select : Program 1} (N p g s : Term n)
    (read : Proof Δ (.eq (.unary select c) (bundle a x d m))) :
    Proof Δ (.eq (.app (RegularPlan.useArgs select) (Multi.pr N p g s c))
      (.ternary afterCode N (pair p (.unary .succ s)) (request g s a x d m))) := by
  let ys := Multi.pr N p g s c
  have hn : Proof Δ (.eq (.app (.proj 0) ys) N) := .equation (.proj 0 ys)
  have hp : Proof Δ (.eq (.app (.proj 1) ys) p) := .equation (.proj 1 ys)
  have z : Proof Δ (.eq (.app (.proj 2) ys) (Anchor.packed g s c)) := .equation (.proj 2 ys)
  have board := firstField (secondField z)
  have st := (unaryComp .pred _ ys board).eqTrans (predSucc _)
  have b := binaryComp retainedBase _ _ ys st (firstField z)
  have data := (unaryComp select _ ys (secondField (secondField z))).eqTrans read
  have offer := (ternaryComp RegularPlan.offer _ _ _ ys (binaryComp .pairCode _ _ ys b st)
    (firstField data) (secondField data)).eqTrans (plan _ _ _ _ _ _)
  exact ternaryComp afterCode _ _ _ ys hn (binaryComp .pairCode _ _ ys hp board) offer

end Seal.Regular
end Ledger
end Depth
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
