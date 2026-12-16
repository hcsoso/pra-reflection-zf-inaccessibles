import TimeTravelZF.TripAgreementProofTreeDepthLedgerMinimumMirror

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

def castStore {a' b' c' : Term n} (e : Proof Δ (.eq a a')) (u : Proof Δ (.eq b b'))
    (v : Proof Δ (.eq c c')) (h : Proof Δ (Store.valid N p s a' b' c')) :
    Proof Δ (Store.valid N p s a b c) := by
  have len := mapOne Lists.size e
  have cfg := mapTwo .pairCode (mapTwo .pairCode (Proof.refl N)
    (mapTwo .pairCode (Proof.refl p) (mapTwo .pairCode (Proof.refl s) e))) (mapTwo .pairCode u v)
  have q := Proof.conjRight h
  exact .conjIntro (len.eqTrans ((Proof.conjLeft h).eqTrans (mapOne Lists.size u.symmEq)))
    (.conjIntro (len.eqTrans ((Proof.conjLeft q).eqTrans (mapOne Lists.size v.symmEq)))
      ((mapTwo (Inputs.check (Entries.step Store.inspect)) len
        (mapTwo .pairCode e cfg)).eqTrans (.conjRight q)))

def storeAt (N p out z : Term n) :=
  Store.valid N p out (book z) (savedPackets z) (savedProofs z)

def unpackStore (e : Proof Δ (.eq z (pack log cs ann refs ms stack trees)))
    (h : Proof Δ (Store.valid N p s log stack trees)) : Proof Δ (storeAt N p s z) := by
  have last := Annotation.tail (Annotation.tail (Annotation.tail e))
  exact castStore (Annotation.head (Annotation.head e)) (Annotation.head last) (Annotation.tail last) h

def saved (A : F) (N p out j z : Term n) :=
  Formula.conj (storeAt N p out z) (Context.linked (contextAt A j) (proofs z) (packets z))

def moveSaved (A : F) (e : Proof Δ (.eq z t)) (h : Proof Δ (saved A N p s j t)) :
    Proof Δ (saved A N p s j z) := by
  have a := mapOne .leftCode e
  have b := mapOne .rightCode (mapOne .rightCode e)
  have c := mapOne .rightCode b
  exact .conjIntro (castStore (mapOne .leftCode a) (mapOne .leftCode c) (mapOne .rightCode c)
    (.conjLeft h)) (castMirror (.refl _) (mapOne .rightCode a) (mapOne .leftCode b) (.conjRight h))

def saveStage (A : F) (check : Proof Δ (atPage A N p b s d w j z))
    (h : Proof Δ (saved A N p s j z)) :
    Proof Δ (saved A N p s (.unary .succ j) (update A j z N b d w)) := by
  have tail : Proof Δ (Store.tail N p s (book z) (savedFrame j w) (pageAt N b j)
      (contextAt A j) (stackAt d (count b) w j) (proofs z) (packets z)) :=
    .conjIntro (Context.reframe (savedEnv j w) check) (.conjRight h)
  exact .conjIntro (unpackStore (.refl _) (Store.append (.conjLeft h) tail
    (question A) (originAt N b j) (fresh N (layer N b j)) .zero .zero (notes z) (links z)))
    (nextMirror A N b d w (.conjRight h))

def verified (A : F) (a N p b out d w j : Term n) :=
  Formula.conj (stage A a N p b out d w j) (saved A N p out j (run A j a N b d w))

def beginVerified (A : F) (x k : Term n)
    (store : Proof Δ (Store.valid N p s log stack trees))
    (old : Proof Δ (Context.usable N p s log w (neg (goal A)) d c)) :
    Proof Δ (verified A (seed A w d c log stack trees) N p (mid N s x (lengthTwo k))
      (post N s x k) d w .zero) :=
  .conjIntro (firstStage A x k stack trees old)
    (moveSaved A (start _ _ _ _ _ _) (.conjIntro
      (unpackStore (.refl _) (Store.draw x (lengthTwo k) store)) (startMirror A w d c log stack trees)))

def advanceVerified (A : F)
    (lt : Proof Δ (Internal.lower (.unary .succ k) (.unary .succ j)))
    (budget : Proof Δ (funds A N s w))
    (old : Proof Δ (verified A a N p (mid N s x (lengthTwo k)) (post N s x k) d w j)) :
    Proof Δ (verified A a N p (mid N s x (lengthTwo k)) (post N s x k) d w (.unary .succ j)) :=
  .conjIntro (nextStage A lt budget (.conjLeft old))
    (moveSaved A (step _ _ _ _ _ _ _) (saveStage A (d := d) (w := w)
      (b := mid N s x (lengthTwo k)) (.conjLeft old) (.conjRight old)))

theorem substVerified {m : Nat} (A : F) (a N p b out d w j : Term n) (σ : Fin n → Term m) :
    (verified A a N p b out d w j).subst σ =
      verified A (a.subst σ) (N.subst σ) (p.subst σ) (b.subst σ) (out.subst σ)
        (d.subst σ) (w.subst σ) (j.subst σ) := by
  simp only [verified,substStage,saved,storeAt,Store.valid,Entries.allAt,Store.config,
    ProofTree.config,Context.linked,Inputs.aligned,Inputs.passes,Inputs.bad,Inputs.bundle,
    contextAt,receiver,parameters,rest,mapped,indices,book,proofs,savedPackets,savedProofs,
    packets,neg,push,Term.numeral,val,size,pair,fst,snd,Formula.subst,substRun,
    Term.subst_binary,Term.subst_unary,Term.subst_zero]
end Minimum.Build

end Ledger
end Depth
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
