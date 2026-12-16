import TimeTravelZF.TripAgreementProofTreeDepthLedgerSealPlanCaller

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

open Cert (sent)

def route (N p g s x xs : Term n) (nz : Proof Δ (nonzeroTerm (fst w)))
    (tag : Proof Δ (.eq (hd (fst w)) (.numeral 3))) :
    let ys := Multi.pr N p g s (control w x xs)
    Proof Δ (.eq (.app Numeric.execute ys) (.app (specialProgram ReturnPlan.leftPlan) ys)) := by
  let ys := Multi.pr N p g s (control w x xs)
  have z : Proof Δ (.eq (.app (.proj 2) ys) (Anchor.packed g s (control w x xs))) := .equation (.proj 2 ys)
  have ctl := secondField (secondField z)
  have h := firstField ctl
  have kind := unaryComp .leftCode _ ys (firstField (secondField ctl))
  have top := (unaryComp .leftCode _ ys (unaryComp .pred _ ys kind)).eqTrans tag
  have room := fitOfGap ((addComm _ (gap (hd (fst w)) (tl (fst w)))).eqTrans
    ((nodeGap _ _).symmEq.eqTrans (PairRange.nonempty nz)))
  have bd := extendBound (replaceBound (.refl _) (mapOne .succ tag) room)
    (fitOfGap ((addSucc (.numeral 3) .zero).eqTrans (mapOne .succ (addZero _))))
  have test := (binaryComp .sub _ _ ys (numeralEquation ys 3) kind).eqTrans
    ((mapTwo .sub (.refl _) bd.symmEq).eqTrans (subBound _ _))
  refine takeZero _ _ _ ys h ?_
  refine takeZero _ _ _ ys h ?_
  refine takeZero _ _ _ ys h ?_
  refine takeZero _ _ _ ys h ?_
  refine takeZero _ _ _ ys h ?_
  refine takeZero _ _ _ ys test ?_
  exact takeLt 3 _ top (.refl _)

def emitLeft (N p g s x xs : Term n) (nz : Proof Δ (nonzeroTerm (fst w)))
    (tag : Proof Δ (.eq (hd (fst w)) (.numeral 3))) :
    Proof Δ (.eq (.ternary emit N p (Anchor.packed g s (control w x xs)))
      (.ternary afterCode N (pair (tableAt p) (.unary .succ s)) (request s w x))) :=
  (emitEq compiler Numeric.execute N p _).eqTrans
    ((route _ _ _ _ _ _ nz tag).eqTrans (execute _ _ _ _ _ _ _))

end Seal.LeftPlan
end Ledger
end Depth
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
