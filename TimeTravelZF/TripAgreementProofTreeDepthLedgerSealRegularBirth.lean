import TimeTravelZF.TripAgreementProofTreeDepthLedgerSealRegularNextDenial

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

open Track.Batch (noteAt refAt)
variable {tape m ann₀ refs₀ ms₀ cs₀ : Term n}

def readyFrame (N : Term n)
    (edge : Proof Δ (boundedEdge (pinned N g s y) y a)) (d m : Term n) :
    Proof Δ (ObjectWalk.Mixed.initialized (offered N g s y) (note N g s a y d m) (frame a y)) := by
  have first := Proof.conjLeft (Proof.conjRight edge)
  have second := Proof.conjLeft edge
  have reps := Proof.conjLeft (Env.unpack (Proof.refl (Δ := Δ) (frame a y)))
  have live := Env.liveMap reps (Env.extend first
    (Env.extend second (Env.emptyLive (extendBound second (incBound (fitOfGap (zeroAdd _)))))))
  exact .conjIntro (ObjectWalk.Mixed.onEncoded _ _ _ _ _ _ _ _
    (ObjectWalk.Mixed.save N (Anchor.index s g) live)) (.refl _)

def address (log b c : Term n) :=
  Links.ref (size log) question depsCtx (annotations b c) (references b c)

def held (p d m log b c : Term n) (ok : Proof Δ (Anchor.valid N g s))
    (pos : Proof Δ (nonzeroTerm (amount s))) (cap : Proof Δ (Internal.lower N (.numeral 2)))
    (edge : Proof Δ (boundedEdge (pinned N g s y) y a)) :
    Proof Δ (Track.holds N p (offered N g s y) (insertedLog N g s a y d m log b c)
      question (saved s a y d m) (note N g s a y d m) (address log b c)
      (frame a y) (Env.obj (frame a y))) := by
  let q := base N g s y
  have e := Support.Check.header (Δ := Δ) (count q) (.unary .succ (count q)) (count q)
    (Birth.fresh N q) (Birth.mark N q) (sheet N g s y) (Birth.fresh N q) .zero .zero
    (frame a y) (stash d m)
  have eq := (mapOne .leftCode (pairFields.right (Γ := Δ) (size log)
    (pair question (pair depsCtx (pair (annotations b c) (references b c)))))).eqTrans (pairFields.left _ _)
  exact Track.pack ⟨ticketAt p a y d m log _ _ ok pos cap,eq,.conjRight e,readyFrame N edge d m⟩

def secondSlot (a y : Term n) :
    Proof Δ (Travel.slot (Env.obj (frame a y)) .one y) := by
  have e := Proof.conjLeft (Env.unpack (Proof.refl (Δ := Δ) (frame a y)))
  exact (mapTwo Lists.lookup e (.refl _)).eqTrans (Track.behind a (lookupFirst _ _))

def selfWalk (init : Proof Δ (ObjectWalk.Mixed.initialized s t (frame a y))) :
    let reps := Env.obj (frame a y)
    Proof Δ (ObjectWalk.Joint.valid question question s reps reps) := by
  have live : Proof Δ (Store.live s (frame a y)) :=
    Inputs.build (.refl _) (.refl _) (.impIntro
      (Agreement.Rows.encode (ObjectWalk.Mixed.reflexive (PRA.under _ init) assumeEq)))
  exact Depth.reflexive (o := 2) (Aux.rawOverlap 0 1) (by decide)
    (inside (secondSlot a y)) live

end Seal.Regular
end Ledger
end Depth
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
