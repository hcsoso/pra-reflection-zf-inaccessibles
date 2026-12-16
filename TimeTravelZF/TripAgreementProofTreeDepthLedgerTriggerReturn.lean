import TimeTravelZF.TripAgreementProofTreeDepthLedgerTriggerEmit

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

namespace TriggerDraw
open Support (clock)
open Support.Check.Origin (stampAt insertionTape collectionTape leftHole rightHole colHole)

def insertTarget (i b c : Term n) := Term.unary TriggerKeys.insertKey (pair i (pair b c))
def collectTarget (a c : Term n) := Term.unary TriggerKeys.collectKey (pair a c)

def insertReturn (old : Running Δ driver gate p j g s (Funding.terminal 18 (pair i (pair b c)) ctx)
      ctx pc w xs log stack trees ann refs ms cs)
    (first : Above Δ s (Facts.pt w i) u v)
    (denied : Proof Δ (mem ctx (neg (insertTarget i b c)))) :
    let N := (source driver).budget p
    let x := Facts.pt w i
    let y := Anchor.index s g
    let t := pick ctx ann (neg (insertTarget i b c))
    let arg := insertArg (count s) (insertData s w c)
    Synced Δ driver p (.unary .succ j) (Mixed.traceFor (insertMoves x y g) t)
      (Mixed.boardFor (inserted N s x y) t) (Mixed.nextFor t arg) := by
  let x := Facts.pt w i
  let y := Anchor.index s g
  have run := old.run.site.sync
  have start := Proof.conjLeft (Proof.conjRight run.state)
  have path := Store.route (Proof.conjLeft old.sites) old.data denied
  have play := playInsert start first (withinPrev (Funding.minimum old.run.funds.localBound))
  have firstDraw := Birth.preserve x (.numeral 2) (Denials.unpack (Proof.conjLeft path.ret))
  have second := Birth.preserve y (.numeral 2) firstDraw
  have ret := Birth.later y .one second (Denials.positive _)
  exact Cert.Vault.Special.resume path.jump (Multi.finish run play ret (emitInsert _ _ _ _ _ _ path.sel))

def collectReturn (old : Running Δ driver gate p j g s (Funding.terminal 19 (pair a c) ctx)
      ctx pc w xs log stack trees ann refs ms cs)
    (denied : Proof Δ (mem ctx (neg (collectTarget a c)))) :
    let N := (source driver).budget p
    let x := Anchor.index s g
    let t := pick ctx ann (neg (collectTarget a c))
    let arg := collectArg (count s) (collectData s w a c)
    Synced Δ driver p (.unary .succ j) (Mixed.traceFor (collectMoves x g) t)
      (Mixed.boardFor (collected N s x) t) (Mixed.nextFor t arg) := by
  let x := Anchor.index s g
  have run := old.run.site.sync
  have start := Proof.conjLeft (Proof.conjRight run.state)
  have path := Store.route (Proof.conjLeft old.sites) old.data denied
  have play := playCollect start (withinPrev (withinPrev (Funding.minimum old.run.funds.localBound)))
  have first := Birth.preserve x (.numeral 4) (Denials.unpack (Proof.conjLeft path.ret))
  have ret := Birth.later x .one first (Denials.positive _)
  exact Cert.Vault.Special.resume path.jump (Multi.finish run play ret (emitCollect _ _ _ _ _ _ path.sel))

end TriggerDraw

end Ledger
end Depth
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
