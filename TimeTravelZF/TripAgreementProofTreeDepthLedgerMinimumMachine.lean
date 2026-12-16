import TimeTravelZF.TripAgreementProofTreeDepthLedgerMinimumRespond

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

namespace Minimum.Reply

def control (w xs : Term n) := pair .zero (pair w xs)

def route (N p g s xs : Term n) (kind : Proof Δ (.eq (fst w) (.numeral 2))) :
    let ys := Multi.pr N p g s (control w xs)
    Proof Δ (.eq (.app Numeric.execute ys) (.app (Numeric.specialProgram ReturnPlan.minimumReply) ys)) := by
  let ys := Multi.pr N p g s (control w xs)
  have z : Proof Δ (.eq (.app (.proj 2) ys) (Anchor.packed g s (control w xs))) := .equation (.proj 2 ys)
  have ctl := secondField (secondField z)
  have h := firstField ctl
  have tag := (unaryComp .leftCode _ ys (firstField (secondField ctl))).eqTrans kind
  refine takeZero _ _ _ ys h ?_
  refine takeZero _ _ _ ys h ?_
  refine takeZero _ _ _ ys h ?_
  refine takeZero _ _ _ ys h ?_
  refine takeZero _ _ _ ys h ?_
  exact takeLt 2 _ tag (Orient.selectYes (Orient.equalYes tag (numeralEquation ys 2)) (.refl _))

def emitReply (N p g s x xs : Term n) (kind : Proof Δ (.eq (fst w) (.numeral 2))) :
    let i := lhs x
    let arg := argument i (rhs (rhs x)) (Env.get xs (.unary .succ i))
    Proof Δ (.eq (.ternary emit N p (Anchor.packed g s (control w (push x xs))))
      (.ternary afterCode N (pair (tableAt p) (.unary .succ s)) (pair .zero (pair (hd xs) arg)))) := by
  let c := control w (push x xs)
  let ys := Multi.pr N (tableAt p) g s c
  have hn : Proof Δ (.eq (.app (.proj 0) ys) N) := .equation (.proj 0 ys)
  have hp : Proof Δ (.eq (.app (.proj 1) ys) (tableAt p)) := .equation (.proj 1 ys)
  have z : Proof Δ (.eq (.app (.proj 2) ys) (Anchor.packed g s c)) := .equation (.proj 2 ys)
  have board := firstField (secondField z)
  have env := binaryComp .pairCode _ _ ys (firstField z) ((unaryComp .pred _ ys board).eqTrans (predSucc _))
  have data := secondField (secondField (secondField z))
  have plan := (ternaryComp ReturnPlan.minimumReply _ _ _ ys hn env data).eqTrans (replyEq _ _ _ _ _)
  exact (emitEq compiler Numeric.execute N p _).eqTrans ((route _ _ _ _ _ kind).eqTrans
    (ternaryComp afterCode _ _ _ ys hn (binaryComp .pairCode _ _ ys hp board) plan))

def recodeSpecial {arg out : Term n}
    (old : SpecialReturn Δ driver gate p i g s log stack trees t r arg out) :
    Synced Δ driver p (.unary .succ i) (Mixed.traceFor g t) (Mixed.boardFor s t)
      (control (Annotation.frame t) (shifted arg (origin t) (Annotation.deps t))) := by
  have eq : Proof Δ (.eq (Mixed.frameFor t) (Annotation.frame t)) := Mixed.selectZero _ _ old.zero
  have live := liveEq (mapOne .leftCode eq.symmEq) (Proof.conjLeft old.guard)
  exact Cert.Vault.Special.recode ((specialControl _ _ _ live).eqTrans
    (mapTwo .pairCode (.refl _) (mapTwo .pairCode eq (.refl _)))) old.back.run

end Minimum.Reply

end Ledger
end Depth
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
