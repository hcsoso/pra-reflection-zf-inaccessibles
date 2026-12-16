import TimeTravelZF.TripAgreementProofTreeDepthLedgerMinimumInduction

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

def packetParts (z : Term n) :
    Proof Δ (.eq (packet (noteAt z) (refAt z) (images z)) z) :=
  (mapTwo .pairCode (.refl _) (PairRange.allPairs (snd z))).eqTrans (PairRange.allPairs z)

def ptrRewrite (f x y c : Term n) :
    Proof Δ (.eq (pointer (rewritten f x y c)) (pointer c)) :=
  (packetEq _ _ _ _ _ _).eqTrans (packetParts _)

def ptrRetag (y c : Term n) :
    Proof Δ (.eq (pointer (.binary replaceCode c y)) (pointer c)) :=
  (Context.pointerEq (replaceEq c y)).eqTrans (ptrRewrite _ _ _ _)

def moveMirror (w j : Term n) (h : Proof Δ (Context.linked ctx cs ms)) :
    Proof Δ (Context.linked ctx (retag cs w j) ms) := by
  have len := Proof.conjLeft h
  have sz := Proof.conjRight ((sizeLaw replaceCode).prove (Δ := Δ) (sizeRules _) cs .zero (frame w j))
  refine Inputs.build (sz.eqTrans len) (.conjLeft (.conjRight h)) (.impIntro ?_)
  let i := Inputs.witness (Inputs.inspect Context.mirror) (size ctx)
    (bundle .zero ctx (retag cs w j) ms)
  have pos : Proof (inRange ctx i :: Δ) (inRange ctx i) := assumeEq
  have cp := Inputs.available (replaceBound (PRA.under _ len.symmEq) (.refl _) pos)
  have get := Inputs.value (mappedSlot replaceCode (frame w j) cp)
  have old := Context.mirrorRead (Inputs.atRow (PRA.under _ h) pos)
  exact Context.mirrorIn _ ((Context.pointerEq get).eqTrans ((ptrRetag _ _).eqTrans old))

def castMirror {a' b' c' : Term n} (e : Proof Δ (.eq a a')) (u : Proof Δ (.eq b b'))
    (v : Proof Δ (.eq c c')) (h : Proof Δ (Context.linked a' b' c')) :
    Proof Δ (Context.linked a b c) := by
  have len := mapOne Lists.size e
  have q := Proof.conjRight h
  exact .conjIntro ((mapOne Lists.size u).eqTrans ((Proof.conjLeft h).eqTrans len.symmEq))
    (.conjIntro ((mapOne Lists.size v).eqTrans ((Proof.conjLeft q).eqTrans len.symmEq))
      ((mapTwo (Inputs.check (Inputs.inspect Context.mirror)) len
        (mapTwo .pairCode (.refl _) (mapTwo .pairCode e (mapTwo .pairCode u v)))).eqTrans
          (.conjRight q)))

def unpackMirror {r' l' ms' cs' : Term n}
    (e : Proof Δ (.eq z (pack l' cs' ann refs ms' r' trees)))
    (h : Proof Δ (Context.linked ctx cs' ms')) :
    Proof Δ (Context.linked ctx (proofs z) (packets z)) :=
  castMirror (.refl _) (Annotation.tail (Annotation.head e))
    (Annotation.head (Annotation.tail (Annotation.tail e))) h

def startMirror (A : F) (w d c log stack trees : Term n) :
    let z := seed A w d c log stack trees
    Proof Δ (Context.linked (contextAt A .zero) (proofs z) (packets z)) :=
  unpackMirror (.refl _) (castMirror (zeroContext A) (.refl _) (.refl _)
    (Context.linkedAdd Context.linkedEmpty (packetEq _ _ _ _ _ _) _))

def nextMirror (A : F) (N b d w : Term n)
    (h : Proof Δ (Context.linked (contextAt A j) (proofs z) (packets z))) :
    let u := update A j z N b d w
    Proof Δ (Context.linked (contextAt A (.unary .succ j)) (proofs u) (packets u)) := by
  let x := recordAt d (count b) w j
  let t := note N b d w j
  let r := Links.ref (size (book z)) (question A) (contextAt A j) (notes z) (links z)
  let c := denialTree (question A) x (frame w j) t r (Env.obj (savedFrame j w))
  have e := (ptrRewrite (Δ := Δ) (trial A j) x (frame w (.unary .succ j)) c).eqTrans
    (packetEq _ _ _ _ _ _)
  exact unpackMirror (.refl _) (castMirror (nextContext A j) (.refl _) (.refl _)
    (appendAligned (moveMirror w (.unary .succ j) h) (Context.mirrorIn _ e)))

end Minimum.Build

end Ledger
end Depth
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
