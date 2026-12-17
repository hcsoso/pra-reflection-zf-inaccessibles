import TimeTravelZF.TripAgreementProofTreeDepthLedgerSealRegularPlan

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

def routeInitial {ys : Fin 3 → Term n} (h : Multi.Route Δ ys 20) :
    Proof Δ (.eq (.app Numeric.execute ys) (.app (RegularPlan.useArgs RegularPlan.initialArgs) ys)) := by
  refine h.draw (by decide) (by decide) ?_
  refine h.miss 17 (by decide) (h.miss 21 (by decide) (h.miss 23 (by decide) ?_))
  refine takeSucc _ _ _ ys (Proof.impElim (zeroCases _) h.head) ?_
  refine takeSucc _ _ _ ys (Proof.impElim (zeroCases _) h.head) ?_
  exact h.hit (.refl _)

def routeRenewed (N p g s x xs : Term n) (kind : Proof Δ (.eq (fst w) .one)) :
    let ys := Multi.pr N p g s (LeftPlan.control w x xs)
    Proof Δ (.eq (.app Numeric.execute ys) (.app (RegularPlan.useArgs RegularPlan.renewedArgs) ys)) := by
  let ys := Multi.pr N p g s (LeftPlan.control w x xs)
  have z : Proof Δ (.eq (.app (.proj 2) ys) (Anchor.packed g s (LeftPlan.control w x xs))) :=
    .equation (.proj 2 ys)
  have ctl := secondField (secondField z)
  have h := firstField ctl
  have tag := (unaryComp .leftCode _ ys (firstField (secondField ctl))).eqTrans kind
  refine takeZero _ _ _ ys h ?_
  refine takeZero _ _ _ ys h ?_
  refine takeZero _ _ _ ys h ?_
  refine takeZero _ _ _ ys h ?_
  refine takeZero _ _ _ ys h ?_
  refine underLimit (q := 1) 3 (by decide) _ tag ?_
  exact Orient.selectNo (Orient.equalNo tag (numeralEquation ys 2) (Anchor.distinct 1 2 (by decide)))
    (takeZero _ _ _ ys h (.refl _))

def emitInitial (N p g s i a ctx pc w xs : Term n) :
    let c := Multi.leaf 20 (pair i a) ctx pc w xs
    Proof Δ (.eq (.ternary emit N p (Anchor.packed g s c))
      (.ternary afterCode N (pair (tableAt p) (.unary .succ s))
        (request g s (Facts.pt w a) (Facts.pt w i) (Exit.get ctx xs (neg (target a)))
          (Exit.get ctx xs (joinCode 1 i a))))) := by
  have h := Multi.route (Δ := Δ) N (tableAt p) g s .zero 20 (pair i a) ctx .zero .zero pc w xs
  exact (emitEq compiler Numeric.execute N p _).eqTrans
    ((routeInitial h).eqTrans (prepare _ _ _ _ (initialArgs _ _ _ _ _ _)))

def emitRenewed (N p g s x xs : Term n) (kind : Proof Δ (.eq (fst w) .one)) :
    Proof Δ (.eq (.ternary emit N p (Anchor.packed g s (LeftPlan.control w x xs)))
      (.ternary afterCode N (pair (tableAt p) (.unary .succ s))
        (request g s (Facts.pt w .zero) (lhs x) (hd xs) (lhs (rhs x))))) :=
  (emitEq compiler Numeric.execute N p _).eqTrans
    ((routeRenewed _ _ _ _ _ _ kind).eqTrans (prepare _ _ _ _ (renewedArgs _ _ _)))

end Seal.Regular
end Ledger
end Depth
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
