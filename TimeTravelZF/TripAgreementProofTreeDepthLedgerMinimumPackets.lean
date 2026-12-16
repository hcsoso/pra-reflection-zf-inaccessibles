import TimeTravelZF.TripAgreementProofTreeDepthLedgerMinimumVerified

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

namespace Minimum.Build

/-- Recover the packet test at the requested owner, including when a
saved certificate carries a different program counter. -/
def packetRows (checked : Proof Δ (Context.checks N p s log y ctx xs cs))
    (linked : Proof Δ (Context.linked ctx cs ms)) :
    Proof Δ (Inputs.aligned testAt (baseAt N p s log y (Env.obj y)) ctx xs ms) := by
  refine Inputs.build (.conjLeft checked) (.conjLeft (.conjRight linked)) (.impIntro ?_)
  let i := Inputs.witness (Inputs.inspect testAt) (size ctx)
    (bundle (baseAt N p s log y (Env.obj y)) ctx xs ms)
  have pos : Proof (inRange ctx i :: Δ) (inRange ctx i) := assumeEq
  have h := Context.take (Inputs.atRow (PRA.under _ checked) pos)
  have eq := Context.mirrorRead (Inputs.atRow (PRA.under _ linked) pos)
  exact Inputs.change (.refl _) (.refl _) ((Reframe.samePacket y (.conjLeft h)).eqTrans eq)
    (ProofTree.active (Reframe.exactFrame h))

def mirrors (ctx ann refs ms : Term n) :=
  Formula.conj (aligned (Track.Batch.mirror false) .zero ctx ann ms)
    (aligned (Track.Batch.mirror true) .zero ctx refs ms)

def allPackets (checked : Proof Δ (Context.checks N p s log y ctx xs cs))
    (linked : Proof Δ (Context.linked ctx cs ms)) (m : Proof Δ (mirrors ctx ann refs ms)) :
    Proof Δ (Track.Batch.allRows N p s log y (Env.obj y) ctx xs ann refs ms) :=
  .conjIntro (packetRows checked linked) m

def castAligned {op : Program 2} {a' b' c' : Term n} (e : Proof Δ (.eq a a'))
    (u : Proof Δ (.eq b b')) (v : Proof Δ (.eq c c')) (h : Proof Δ (aligned op .zero a' b' c')) :
    Proof Δ (aligned op .zero a b c) := by
  have len := mapOne Lists.size e
  have q := Proof.conjRight h
  exact .conjIntro ((mapOne Lists.size u).eqTrans ((Proof.conjLeft h).eqTrans len.symmEq))
    (.conjIntro ((mapOne Lists.size v).eqTrans ((Proof.conjLeft q).eqTrans len.symmEq))
      ((mapTwo (Inputs.check (Inputs.inspect op)) len
        (mapTwo .pairCode (.refl _) (mapTwo .pairCode e (mapTwo .pairCode u v)))).eqTrans
          (.conjRight q)))

def castMirrors {a' b' c' d' : Term n} (e : Proof Δ (.eq a a'))
    (u : Proof Δ (.eq b b')) (v : Proof Δ (.eq c c')) (z : Proof Δ (.eq d d'))
    (h : Proof Δ (mirrors a' b' c' d')) : Proof Δ (mirrors a b c d) :=
  .conjIntro (castAligned e u z (.conjLeft h)) (castAligned e v z (.conjRight h))

def firstMirrors (f t r g : Term n) :
    Proof Δ (mirrors (push f .zero) (push t .zero) (push r .zero) (push (packet t r g) .zero)) := by
  have e := Proof.refl (Δ := Δ) (packet t r g)
  exact .conjIntro (Inputs.extend (Inputs.initial _ _) (Track.Batch.mirrorIn false f
    (Annotation.head e).symmEq)) (Inputs.extend (Inputs.initial _ _)
      (Track.Batch.mirrorIn true f (Annotation.head (Annotation.tail e)).symmEq))

def moreMirrors (f t r g : Term n) (h : Proof Δ (mirrors ctx ann refs ms)) :
    Proof Δ (mirrors (snoc ctx f) (snoc ann t) (snoc refs r) (snoc ms (packet t r g))) := by
  have e := Proof.refl (Δ := Δ) (packet t r g)
  exact .conjIntro (appendAligned (.conjLeft h) (Track.Batch.mirrorIn false f
    (Annotation.head e).symmEq)) (appendAligned (.conjRight h)
      (Track.Batch.mirrorIn true f (Annotation.head (Annotation.tail e)).symmEq))

def appendPage (orig i v pc l : Term n) (old : Proof Δ (Pages.valid N p s log stack))
    (live : Proof Δ (Track.Batch.allRows N p (view s u) log w (Env.obj w) ctx xs ann refs ms)) :
    let item := Mixed.item (size log) orig i v pc l w u ctx xs ann refs
    Proof Δ (Pages.valid N p s (snoc log item) (snoc stack ms)) := by
  let item := Mixed.item (size log) orig i v pc l w u ctx xs ann refs
  have len := Proof.conjLeft old
  have slot := (mapTwo Lists.lookup (.refl (snoc stack ms)) len).eqTrans (Birth.last stack ms)
  exact .conjIntro ((Birth.length _ _).eqTrans ((mapOne .succ len).eqTrans (Birth.length _ _).symmEq))
    (Entries.append (Entries.move (.conjRight old) (fun h => Pages.preserve item ms h))
      (Pages.encode orig i v pc l (Pages.assign slot (appendAll item live))))

end Minimum.Build

end Ledger
end Depth
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
