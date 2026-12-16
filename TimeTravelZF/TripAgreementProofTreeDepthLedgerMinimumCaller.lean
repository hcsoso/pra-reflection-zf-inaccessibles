import TimeTravelZF.TripAgreementProofTreeDepthLedgerMinimumRows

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

namespace Minimum

def denialTree (f x y t r m : Term n) :=
  node (header (neg f) x y (packet t r m)) .zero .zero

def fromCaller {m : Term n} (labels : Term n)
    (call : Proof Δ (Track.caller N p s log f x t r w m g y (Env.obj y))) :
    Proof Δ (checked labels N p s log y (neg g) x (denialTree g x y t r m)) := by
  have D := Track.read (Proof.conjLeft call)
  have E := Proof.refl (Δ := Δ) (packet t r m)
  have et := (Annotation.head E).symmEq
  have er := (Annotation.head (Annotation.tail E)).symmEq
  have em := (Annotation.tail (Annotation.tail E)).symmEq
  have ok : Proof Δ (condition N p s log y (Env.obj y) (hd (neg g)) x t r m
      (sourceF r) (Annotation.frame t) (tl (neg g))) :=
    transfer D.source.symmEq D.frame.symmEq (tailEq (.numeral 8) g).symmEq
      (.impIntro (PRA.under _ call))
  have data := transfer (mapOne .leftCode (mapOne .rightCode er)) (frameEq et) (.refl _)
    (repack et er em ok)
  exact .conjIntro (ProofTree.leaf (give (z := packet t r m) (d := neg g) data) (Store.denialTag g))
    (.conjIntro (Inspect.leaf (q := 8) (by decide)
      (Atomic.other (by decide) (by decide) (by decide) (by decide)))
    (.conjIntro (Deep.leaf (q := 8) (by decide) (Truth.denial y g x))
      (TreeCheck.leaf (q := 8) (by decide)
        (TreeCheck.other (by decide) (by decide) (by decide) (by decide) (by decide)))))

def savedCaller (A : F) (i : Term n)
    (held : Proof Δ (Track.holds N p s log (question A) x t r (savedFrame i w)
      (Env.obj (savedFrame i w))))
    (bound : Proof Δ (Internal.lower (size (Env.obj w)) (.numeral (lowerBody A).obj)))
    (live : Proof Δ (Store.live s w)) :
    Proof Δ (Track.caller N p s log (question A) x t r (savedFrame i w)
      (Env.obj (savedFrame i w)) (question A) (frame w i) (Env.obj (frame w i))) := by
  have e := savedEnv (Δ := Δ) i w
  have same := Proof.conjLeft e
  have num := Cert.Vault.Frozen.codeEq (Proof.conjRight e) (Proof.refl (question A))
  have eq := Encode.tag 11 (Encode.ident (Δ := Δ) (form (lowerBody A)))
  have room := replaceBound (mapOne Lists.size (Proof.conjLeft (Env.extendEq (Δ := Δ) true w i))).symmEq
    (.refl _) bound
  have V := ObjectWalk.Scoped.equality eq.symmEq
    (Depth.reflexive (.exN (lowerBody A)) (Nat.le_refl _) room (Store.liveNumber i live))
  exact .conjIntro held (.conjIntro (Links.formulaEq (.refl _)) (.conjIntro num
    (.conjIntro (ObjectWalk.Pass.bindings same (.refl _) (.conjLeft V))
      (ObjectWalk.Pass.bindings (mapTwo (Lists.transform (.proj 1)) same (.refl .one))
        (.refl _) (.conjRight V)))))

def checkedAt (A : F) (labels p s x d w log ctx ann refs : Term n)
    (lt : Proof Δ (Internal.lower (.unary .succ k) (.unary .succ i)))
    (paid : Proof Δ (Internal.lower N (Funding.required (goal A))))
    (early : Proof Δ (Env.live (count s) (Env.obj w)))
    (bound : Proof Δ (Internal.lower (size (Env.obj w)) (.numeral (lowerBody A).obj)))
    (live : Proof Δ (Store.live s w)) :
    let b := mid N s x (lengthTwo k)
    let z := recordAt d (count b) w i
    let f := question A
    let tree := denialTree f z (frame w i) (note N b d w i) (Links.ref (size log) f ctx ann refs)
      (Env.obj (savedFrame i w))
    Proof Δ (checked labels N p (post N s x k) (indexRow N b d w i log f ctx ann refs)
      (frame w i) (neg f) z tree) :=
  fromCaller labels (savedCaller A i (holdsAt A p s x d w log ctx ann refs lt paid early)
    bound (Store.liveDraw N x (lengthTwo k) live))

end Minimum

end Ledger
end Depth
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
