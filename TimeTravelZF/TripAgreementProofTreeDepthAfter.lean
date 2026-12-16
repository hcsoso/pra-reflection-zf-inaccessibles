import TimeTravelZF.TripAgreementProofTreeDepthGifts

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

/-- Extra draws change the board and trace within a single compiler
step. The proof table can only be resumed after the trip. -/
def resumeAfter {arg out : Term n} (safe : Proof Δ (sites gate log)) (past : Proof Δ (origins log))
    (rows : Proof Δ (Store.state ((source driver).budget p) p s log stack trees w ctx xs ann refs ms cs))
    (denied : Proof Δ (mem ctx (neg f)))
    (back : Store.Landing Δ driver gate p i g s log stack trees (pick ctx ann (neg f))
      (pick ctx refs (neg f)) arg out)
    (nz : Proof Δ (nonzeroTerm (Annotation.left (pick ctx ann (neg f))))) :
    let t := pick ctx ann (neg f)
    let r := pick ctx refs (neg f)
    let z := pointer out
    Running Δ driver gate p (.unary .succ i) (Mixed.traceFor g t) (Mixed.boardFor s t)
      (Annotation.left t) (push (sourceF r) (Links.context r)) (.unary .succ (counter t))
      (Mixed.frameFor t) (shifted arg (origin t) (Annotation.deps t)) log stack trees
      (push (noteAt z) (notes r)) (push (refAt z) (children r))
      (push z (Env.get stack (Links.number r))) (push out (Env.get trees (Links.number r))) := by
  have call := selectedCall (Proof.conjRight (Proof.conjLeft rows)) denied
  have c := Track.fromPending call
  have ticket := Track.currentTicket c
  have early := originFetch past (Proof.conjLeft (Track.useCaller c)) nz
  exact ⟨resumeTicket ticket nz back.run, .impElim (onReturn safe rows denied) nz,
    safe, past, back.data, back.bindings,
    restoredBound s (.conjLeft (.conjRight ticket)) early⟩

def afterDraw {arg : Term n}
    (safe : Proof Δ (sites gate log)) (past : Proof Δ (origins log))
    (rows : Proof Δ (Store.state ((source driver).budget p) p s log stack trees w ctx xs ann refs ms cs))
    (denied : Proof Δ (mem ctx (neg f)))
    (proof : Proof Δ (Context.usable ((source driver).budget p) p s log w f arg c))
    (run : let t := pick ctx ann (neg f)
      Synced Δ driver p (.unary .succ i) (Mixed.traceFor g t) (Mixed.boardFor s t) (Mixed.nextFor t arg)) :
    Arrival Δ driver gate p i g s log stack trees ctx ann refs cs f arg c := by
  have path := Store.route (Proof.conjLeft safe) rows denied
  have back := Store.land rows denied path run (Store.invoke rows denied proof)
  exact ⟨back,safe,past,resumeAfter (PRA.under _ safe) (PRA.under _ past) (PRA.under _ rows)
    (PRA.under _ denied) (liftLanding _ back) (branchAssumption _)⟩

def Running.common (old : Running Δ driver gate p i g s (Funding.terminal 17 (pair a b) ctx)
    ctx pc w xs log stack trees ann refs ms cs)
    (denied : Proof Δ (mem ctx (neg (Multi.commonTarget a b)))) :
    Arrival Δ driver gate p i (moveList g s) (Reindex.board ((source driver).budget p) g s)
      log stack trees ctx ann refs cs (Multi.commonTarget a b) (Multi.commonArg (count s))
      (roofProof w a b (count s)) := by
  have path := Store.route (Proof.conjLeft old.sites) old.data denied
  have tape := Multi.commonStep (pc := pc) (w := w) old.run.site.sync
    (enough old.run.funds.localBound) path.sel (Denials.unpack (.conjLeft path.ret)) (Denials.positive _)
  exact afterDraw old.sites old.past (Store.advance (index s g) .zero old.data) denied
    (roofValid _ _ _ _ _ _ _ _) (Cert.Vault.Special.resume path.jump tape)

def Running.bank (old : Running Δ driver gate p i g s (Funding.terminal 21 .zero ctx)
    ctx pc w xs log stack trees ann refs ms cs)
    (denied : Proof Δ (mem ctx (neg Fresh.banks))) :
    Arrival Δ driver gate p i (Multi.bankMoves s g) (Multi.bankBoard ((source driver).budget p) s g)
      log stack trees ctx ann refs cs Fresh.banks (Multi.bankArg (count s)) (bankProof w (count s)) := by
  have path := Store.route (Proof.conjLeft old.sites) old.data denied
  have tape := Multi.bankStep (pc := pc) (w := w) old.run.site.sync
    (withinPrev (withinPrev (minimum old.run.funds.localBound))) path.sel
    (Denials.unpack (.conjLeft path.ret)) (Denials.positive _)
  exact afterDraw old.sites old.past
    (Store.advance (Multi.bankBase s) .zero (Store.advance (index s g) (.numeral 2) old.data)) denied
    (bankValid _ _ _ _ _ _) (Cert.Vault.Special.resume path.jump tape)
end Depth
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
