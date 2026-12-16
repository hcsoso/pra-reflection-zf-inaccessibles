import TimeTravelZF.TripAgreementProofTreeDepthLedgerMinimumFamily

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

def castPages {l' u : Term n} (e : Proof Δ (.eq log l')) (a : Proof Δ (.eq stack u))
    (old : Proof Δ (Pages.valid N p s l' u)) :
    Proof Δ (Pages.valid N p s log stack) := by
  have len := mapOne Lists.size e
  have cfg := mapTwo .pairCode (Proof.refl N) (mapTwo .pairCode (Proof.refl p)
    (mapTwo .pairCode (Proof.refl s) (mapTwo .pairCode e a)))
  exact .conjIntro (len.eqTrans ((Proof.conjLeft old).eqTrans (mapOne Lists.size a.symmEq)))
    ((mapTwo (Inputs.check (Entries.step Pages.inspect)) len
      (mapTwo .pairCode e cfg)).eqTrans (.conjRight old))

def pageData (A : F) (N p s j z : Term n) :=
  Formula.conj (Pages.valid N p s (book z) (savedPackets z))
    (mirrors (contextAt A j) (notes z) (links z) (packets z))

def unpackPages (A : F) (e : Proof Δ (.eq z (pack log cs ann refs ms stack trees)))
    (valid : Proof Δ (Pages.valid N p s log stack))
    (eq : Proof Δ (.eq (contextAt A j) ctx)) (h : Proof Δ (mirrors ctx ann refs ms)) :
    Proof Δ (pageData A N p s j z) := by
  have top := Annotation.head (Annotation.tail e)
  have low := Annotation.tail (Annotation.tail e)
  exact .conjIntro (castPages (Annotation.head (Annotation.head e))
    (Annotation.head (Annotation.tail low)) valid)
    (castMirrors eq (Annotation.head top) (Annotation.tail top) (Annotation.head low) h)

def pageFamily (A : F) : Family A where
  holds N p _ s _ _ j z _ := pageData A N p s j z
  free := by
    intros
    repeat' first | apply QuantifierFree.conj | exact .eq _ _
  subst := by
    intros
    simp only [pageData,Pages.valid,Entries.allAt,Pages.config,mirrors,Inputs.aligned,
      Inputs.passes,Inputs.bad,Inputs.bundle,contextAt,receiver,parameters,rest,mapped,indices,
      book,notes,links,packets,savedPackets,neg,push,Term.numeral,val,size,pair,fst,snd,
      Formula.subst,Term.subst_binary,Term.subst_unary,Term.subst_zero]
  grow := by
    intro m Γ N p b out d w j z extra t rows savedOld old _hit e
    have live := allPackets (Context.reframe (savedEnv j w) rows) (Proof.conjRight savedOld)
      (Proof.conjRight old)
    exact unpackPages A e
      (appendPage (question A) (originAt N b j) (fresh N (layer N b j)) .zero .zero
        (Proof.conjLeft old) live)
      (nextContext A j) (moreMirrors _ _ _ _ (.conjRight old))

def pageStart (A : F) (x k : Term n)
    (store : Proof Δ (Store.valid N p s log stack trees))
    (pages : Proof Δ (Pages.valid N p s log stack))
    (old : Proof Δ (Context.usable N p s log w (neg (goal A)) d c)) :
    Proof Δ ((pageFamily A).joint (seed A w d c log stack trees) N p (mid N s x (lengthTwo k))
      (post N s x k) d w .zero .zero) :=
  .conjIntro (beginVerified A x k store old)
    (unpackPages A (start _ _ _ _ _ _) (Pages.draw x (lengthTwo k) pages)
      (zeroContext A) (firstMirrors _ _ _ _))

def activeStore (A : F) (N p b out d w j z : Term n) :=
  Store.state N p out (book z) (savedPackets z) (savedProofs z)
    (frame w j) (contextAt A j) (stackAt d (count b) w j)
    (notes z) (links z) (packets z) (proofs z)

def completeStore (A : F) (x k : Term n)
    (budget : Proof Δ (funds A N s w))
    (store : Proof Δ (Store.valid N p s log stack trees))
    (pages : Proof Δ (Pages.valid N p s log stack))
    (old : Proof Δ (Context.usable N p s log w (neg (goal A)) d c)) :
    let b := mid N s x (lengthTwo k)
    let j := Term.unary .succ k
    let z := run A j (seed A w d c log stack trees) N b d w
    Proof Δ (activeStore A N p b (post N s x k) d w j z) := by
  have h := (pageFamily A).through budget (pageStart A x k store pages old) (withinSelf _)
  have main := Proof.conjLeft h
  have aux := Proof.conjRight h
  have arch := Proof.conjRight main
  have ready := moveBoard (finalBoard _ _ _) (Proof.conjLeft main)
  exact .conjIntro (.conjIntro (.conjLeft aux)
      (allPackets ready (.conjRight arch) (.conjRight aux)))
    (.conjIntro (.conjLeft arch) (.conjIntro ready (.conjRight arch)))
end Minimum.Build

end Ledger
end Depth
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
