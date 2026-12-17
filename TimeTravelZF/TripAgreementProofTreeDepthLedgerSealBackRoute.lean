import TimeTravelZF.TripAgreementProofTreeDepthLedgerSealBackPlay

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

open LeftPlan (control)
def route4 (N p g s x xs : Term n) (nz : Proof Δ (nonzeroTerm (fst w)))
    (tag : Proof Δ (.eq (hd (fst w)) (.numeral 4))) :
    let ys := Multi.pr N p g s (control w x xs)
    Proof Δ (.eq (.app Numeric.execute ys) (.app (specialProgram (ReturnPlan.backPlan ReturnPlan.sealReply)) ys)) := by
  let ys := Multi.pr N p g s (control w x xs)
  have z : Proof Δ (.eq (.app (.proj 2) ys) (Anchor.packed g s (control w x xs))) := .equation (.proj 2 ys)
  have ctl := secondField (secondField z)
  have h := firstField ctl
  have kind := unaryComp .leftCode _ ys (firstField (secondField ctl))
  have top := (unaryComp .leftCode _ ys (unaryComp .pred _ ys kind)).eqTrans tag
  have room := fitOfGap ((addComm _ (gap (hd (fst w)) (tl (fst w)))).eqTrans
    ((nodeGap _ _).symmEq.eqTrans (PairRange.nonempty nz)))
  have bd := extendBound (replaceBound (.refl _) (mapOne .succ tag) room)
    (Raise.numeralLe 3 5 (by decide))
  have test := (binaryComp .sub _ _ ys (numeralEquation ys 3) kind).eqTrans
    ((mapTwo .sub (.refl _) bd.symmEq).eqTrans (subBound _ _))
  refine takeZero _ _ _ ys h ?_
  refine takeZero _ _ _ ys h ?_
  refine takeZero _ _ _ ys h ?_
  refine takeZero _ _ _ ys h ?_
  refine takeZero _ _ _ ys h ?_
  refine takeZero _ _ _ ys test ?_
  exact skipLt 4 0 _ top (takeLt 4 _ top (.refl _))

def route5 (N p g s x xs : Term n) (nz : Proof Δ (nonzeroTerm (fst w)))
    (tag : Proof Δ (.eq (hd (fst w)) (.numeral 5))) :
    let ys := Multi.pr N p g s (control w x xs)
    Proof Δ (.eq (.app Numeric.execute ys) (.app (specialProgram (ReturnPlan.backPlan ReturnPlan.collectionReply)) ys)) := by
  let ys := Multi.pr N p g s (control w x xs)
  have z : Proof Δ (.eq (.app (.proj 2) ys) (Anchor.packed g s (control w x xs))) := .equation (.proj 2 ys)
  have ctl := secondField (secondField z)
  have h := firstField ctl
  have kind := unaryComp .leftCode _ ys (firstField (secondField ctl))
  have top := (unaryComp .leftCode _ ys (unaryComp .pred _ ys kind)).eqTrans tag
  have room := fitOfGap ((addComm _ (gap (hd (fst w)) (tl (fst w)))).eqTrans
    ((nodeGap _ _).symmEq.eqTrans (PairRange.nonempty nz)))
  have bd := extendBound (replaceBound (.refl _) (mapOne .succ tag) room)
    (Raise.numeralLe 3 6 (by decide))
  have test := (binaryComp .sub _ _ ys (numeralEquation ys 3) kind).eqTrans
    ((mapTwo .sub (.refl _) bd.symmEq).eqTrans (subBound _ _))
  refine takeZero _ _ _ ys h ?_
  refine takeZero _ _ _ ys h ?_
  refine takeZero _ _ _ ys h ?_
  refine takeZero _ _ _ ys h ?_
  refine takeZero _ _ _ ys h ?_
  refine takeZero _ _ _ ys test ?_
  exact skipLt 4 1 _ top (skipLt 5 0 _ top (.refl _))

end Seal.Back
end Ledger
end Depth
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
