import TimeTravelZF.TripAgreementProofTreeWalk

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

open Cert Cert.Vault.Special Annotation
open ObjectWalk.Nested (route)
open Track.Batch (noteAt refAt images packet)
variable {key : Term n}

def objectWalk (old : Proof Δ (walk N p s log t h v m y (tagTerm 10 f) (tagTerm 10 g) x c))
    (ticket : Proof Δ (Mixed.ticket N p s key r t)) :
    let out := sent (origin t) x
    let dst := Mixed.boardFor s t
    Proof Δ (.conj (.eq out (tagTerm 3 (pair (lhs out) (rhs out))))
      (.conj (.eq (sent (origin t) (rhs x)) (rhs out))
      (.conj (agrees dst (lhs out) (lhs out))
        (walk N p s log t (push .zero h) (Env.extended false v (lhs out)) (push (lhs x) m)
          (Env.extended false y (lhs x)) f g (rhs x) (lhs c))))) := by
  have P := object (Proof.conjLeft old)
  have self := Proof.conjLeft (Proof.conjRight P)
  have R := ObjectWalk.Nested.object (Proof.conjRight old) ticket (Proof.conjLeft P) self
  have e := ObjectWalk.Nested.shiftedWitness ticket (Proof.conjLeft P)
  have dst := Occurrence.transport e.symmEq e.symmEq (ObjectWalk.Joint.carryEdge (keyData t)
    (markData t) (Annotation.page t) (Annotation.pivot t) (origin t) (markDot t) self)
  exact .conjIntro (.conjLeft (Transport.objectSent _ (.conjLeft P)))
    (.conjIntro (.conjLeft R) (.conjIntro dst (.conjIntro (.conjRight (.conjRight P))
      (.conjIntro (replaceBindings (.conjLeft (Env.extendEq false _ _)) (.conjLeft (.conjRight R)))
        (ObjectWalk.Reverse.resetRight (.conjLeft (Env.extendEq false _ _))
          (.conjRight (.conjRight R)))))))

def shiftedPacket (t z : Term n) :=
  packet (moved (keyData t) (Annotation.page t) (noteAt z)) (refAt z)
    (shift (images z) (width (Annotation.page t)))

def packetRow (ok : Proof Δ (Track.Batch.entryAt N p s log y (Env.obj y) f x t r m)) :
    Proof Δ (row testAt (baseAt N p s log y (Env.obj y)) f x (packet t r m)) := by
  have E := Proof.refl (Δ := Δ) (packet t r m)
  have et := (Annotation.head E).symmEq
  have er := (Annotation.head (Annotation.tail E)).symmEq
  have em := (Annotation.tail (Annotation.tail E)).symmEq
  exact Track.Batch.give (Track.Batch.transfer (mapOne .leftCode (mapOne .rightCode er))
    (Track.Batch.frameEq et) (.refl _) (Track.Batch.repack et er em ok))

def copiedLeaf (old : Proof Δ (walk N p s log t h v m y f g x c))
    (ticket : Proof Δ (Mixed.ticket N p s key r t))
    (bound : Proof Δ (Internal.lower (Denials.rank key) (Denials.rank g)))
    (same : Proof Δ (compatible g f)) (num : Proof Δ (Vault.Correspondence.agreement y v g f))
    (stop : Proof Δ (Cert.terminalTag f)) :
    let out := sent (origin t) x
    Proof Δ (valid N p (Mixed.boardFor s t) log v f out
      (node (header f out v (shiftedPacket t (pointer c))) .zero .zero)) := by
  have src := Track.Batch.take (active (Proof.conjLeft old))
  have paid := Track.Batch.payEntry src (Proof.conjRight ticket) bound
  refine leaf (packetRow (.impIntro ?_)) stop
  let P := Formula.eq (hd f) (.numeral 8)
  have tag : Proof (P :: Δ) P := assumeEq
  have tagG := (PRA.under P (Proof.conjLeft (Links.weak same))).eqTrans tag
  have route := PRA.under P (Proof.conjRight old)
  have recv := Track.Batch.peelReceiver (PRA.under P same) tag (Proof.conjRight route)
  have arg := Proof.impElim (PRA.under P src) tagG
  have obj := ObjectWalk.Nested.atDenial (markData t) (origin t) (markDot t)
    (Proof.conjLeft route) recv (.conjRight (.conjRight (.conjRight arg)))
  exact Track.Batch.changeBody (PRA.under P same) (PRA.under P num) tag
    (.impElim (PRA.under P paid) tagG) obj
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
