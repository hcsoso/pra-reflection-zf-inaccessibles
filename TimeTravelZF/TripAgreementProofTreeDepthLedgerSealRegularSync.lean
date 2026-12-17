import TimeTravelZF.TripAgreementProofTreeDepthLedgerSealRegularReserve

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

open Annotation (origin keyData markData keyDot markDot counter)
variable {m : Term n}

def large (driver : Program 4) (p : Term n) :
    Proof Δ (Internal.lower ((source driver).budget p) (.numeral 3)) :=
  withinPrev (withinPrev (Funding.minimum (replaceBound (Funding.budgetEq driver p).symmEq (.refl _)
    (.conjLeft (maxBounds (cost (Reindex.root p)) (demand (Reindex.root p)))))))

def synchronize (old : Synced Δ driver p i g s c)
    (pos : Proof Δ (nonzeroTerm (amount s)))
    (play : let N := (source driver).budget p
      Multi.Played Δ N g s (moves g s x) (wholeTape g s x) (offered N g s x))
    (plan : let N := (source driver).budget p
      Proof Δ (.eq (.ternary emit N p (Anchor.packed g s c))
        (.ternary afterCode N (pair (tableAt p) (.unary .succ s)) (request g s a x d m))))
    (eq : Proof Δ (.eq d (Mixed.payload t)))
    (live : Proof Δ (Denials.live ((source driver).budget p) s (keyDot t) (markDot t)
      (origin t) (keyData t) (markData t) (Annotation.page t) (Annotation.pivot t) f))
    (jump : Proof Δ (routes (tableAt p) (Annotation.left t) (counter t) (Annotation.frame t))) :
    Synced Δ driver p (.unary .succ i) (Mixed.traceFor (wholeTape g s x) t)
      (Mixed.boardFor (offered ((source driver).budget p) g s x) t)
      (Mixed.nextFor t (argument s a x d m)) := by
  have ret := returnAt x (Proof.conjLeft (Proof.conjRight old.state)) pos live
  have use := mapTwo .pairCode (Proof.refl (moves g s x))
    (mapTwo .pairCode eq (Proof.refl (argument s a x d m)))
  exact Cert.Vault.Special.resume jump (Multi.finish old play ret
    (plan.eqTrans (mapThree afterCode (.refl _) (.refl _) use)))

def initialReturn (old : Running Δ driver gate p j g s (Funding.terminal 20 (pair i a) ctx)
    ctx pc w xs log stack trees ann refs ms cs)
    (phys : Proof Δ (Physical.aligned s ctx xs cs))
    (clear : Proof Δ (.eq (pin s) .zero))
    (hit : Proof Δ (mem ctx (joinCode 1 i a)))
    (denied : Proof Δ (mem ctx (neg (target a)))) :
    let N := (source driver).budget p
    let t := pick ctx ann (neg (target a))
    let x := Facts.pt w i
    let d := Exit.get ctx xs (neg (target a))
    let m := Exit.get ctx xs (joinCode 1 i a)
    Synced Δ driver p (.unary .succ j) (Mixed.traceFor (wholeTape g s x) t)
      (Mixed.boardFor (offered N g s x) t) (Mixed.nextFor t (argument s (Facts.pt w a) x d m)) := by
  have path := Store.route (Proof.conjLeft old.sites) old.data denied
  have edge := Physical.lookupMember old.data phys hit
  have run := old.run.site.sync
  have start := Proof.conjLeft (Proof.conjRight run.state)
  have room := Funding.enough old.run.funds.localBound
  exact synchronize run (positiveOf (withinPrev room))
    (initialPlay start room (withinPrev (large _ _)) clear edge)
    (emitInitial _ _ _ _ _ _ _ _ _ _) (Exit.getEq path.sel) path.ret path.jump

def renewedReturn (old : Synced Δ driver p i g s (LeftPlan.control w x xs))
    (kind : Proof Δ (.eq (fst w) .one))
    (budget : Proof Δ (.eq (amount s) (.unary .pred ((source driver).budget p))))
    (ptr : Proof Δ (.eq (pin s) (.unary .succ y)))
    (edge : Proof Δ (boundedEdge s (lhs x) y))
    (ticket : Proof Δ (Mixed.ticket ((source driver).budget p) p s f (hd xs) t))
    (jump : Proof Δ (routes (tableAt p) (Annotation.left t) (counter t) (Annotation.frame t))) :
    let N := (source driver).budget p
    Synced Δ driver p (.unary .succ i) (Mixed.traceFor (wholeTape g s (lhs x)) t)
      (Mixed.boardFor (offered N g s (lhs x)) t)
      (Mixed.nextFor t (argument s (Facts.pt w .zero) (lhs x) (hd xs) (lhs (rhs x)))) := by
  have cap := large (Δ := Δ) driver p
  have pos := positiveOf (withinPrev (replaceBound budget.symmEq (.refl _) (Birth.predLower cap)))
  exact synchronize old pos
    (renewedPlay (.conjLeft (.conjRight old.state)) cap budget ptr edge)
    (emitRenewed _ _ _ _ _ _ kind) (.conjLeft ticket) (.conjRight (.conjRight (.conjRight ticket))) jump

end Seal.Regular
end Ledger
end Depth
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
