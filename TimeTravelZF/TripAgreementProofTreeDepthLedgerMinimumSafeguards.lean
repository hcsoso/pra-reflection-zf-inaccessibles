import TimeTravelZF.TripAgreementProofTreeDepthLedgerMinimumLeaves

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

def archives (N p labels s log stack trees : Term n) :=
  Formula.conj (Guard.valid N p s log stack trees)
    (.conj (Deep.Saved.valid log trees) (Saved.valid labels s log trees))

def stored (N p labels s z : Term n) :=
  archives N p labels s (book z) (savedPackets z) (savedProofs z)

def moveEntries {op : Program 2} (e : Proof Δ (.eq log l)) (u : Proof Δ (.eq a b))
    (h : Proof Δ (Entries.allAt op l b)) : Proof Δ (Entries.allAt op log a) :=
  (mapTwo (Inputs.check (Entries.step op)) (mapOne Lists.size e)
    (mapTwo .pairCode e u)).eqTrans h

def unpackArchives (e : Proof Δ (.eq z (pack log cs ann refs ms stack trees)))
    (h : Proof Δ (archives N p labels s log stack trees)) : Proof Δ (stored N p labels s z) := by
  have l := Annotation.head (Annotation.head e)
  have last := Annotation.tail (Annotation.tail (Annotation.tail e))
  have a := Annotation.head last
  have b := Annotation.tail last
  have left := Proof.conjLeft h
  have right := Proof.conjRight h
  have len := mapOne Lists.size l
  have countEq := len.eqTrans ((Proof.conjLeft (Proof.conjRight left)).eqTrans
    (mapOne Lists.size b.symmEq))
  have cfg := mapTwo .pairCode (mapTwo .pairCode (Proof.refl N)
    (mapTwo .pairCode (Proof.refl p) (mapTwo .pairCode (Proof.refl s) l))) (mapTwo .pairCode a b)
  exact .conjIntro (.conjIntro (len.eqTrans ((Proof.conjLeft left).eqTrans (mapOne Lists.size a.symmEq)))
      (.conjIntro countEq (moveEntries l cfg (.conjRight (.conjRight left)))))
    (.conjIntro (.conjIntro countEq (moveEntries l b (.conjRight (.conjLeft right))))
      (.conjIntro countEq (moveEntries l (mapTwo .pairCode (.refl labels)
        (mapTwo .pairCode (.refl s) b)) (.conjRight (.conjRight right)))))

def safeguards (A : F) (N p b out d w j z labels : Term n) :=
  Formula.conj (stored N p labels out z)
    (leaves A labels (board N b out j) b d w j z)

def saveChecks (A : F)
    (rows : Proof Δ (atPage A N p b s d w j z))
    (h : Proof Δ (safeguards A N p b s d w j z labels))
    (hit : Proof Δ (mem (fst s) (pageAt N b j)))
    (e : Proof Δ (.eq t (update A j z N b d w))) :
    Proof Δ (safeguards A N p b s d w (.unary .succ j) t labels) := by
  have prev := Proof.conjLeft h
  have tests := Proof.conjRight h
  let f : Term n := question A
  let i := originAt N b j
  let v := Birth.fresh N (layer N b j)
  let y := savedFrame j w
  let u := pageAt N b j
  have tail : Proof Δ (Guard.tail N p s (book z) y u (contextAt A j)
      (stackAt d (count b) w j) (proofs z)) :=
    .conjIntro (Context.reframe (savedEnv j w) rows) (.conjLeft tests)
  have g := Guard.append (ms := packets z) (Proof.conjLeft prev) tail f i v .zero .zero (notes z) (links z)
  have deep := Deep.Saved.append f i v .zero .zero y u (notes z) (links z)
    (Proof.conjLeft (Proof.conjRight prev)) (Proof.conjLeft (Proof.conjRight tests))
  have ledger := Saved.append f i v .zero .zero y (notes z) (links z)
    (Proof.conjRight (Proof.conjRight prev)) hit (Proof.conjRight (Proof.conjRight tests))
  exact .conjIntro (unpackArchives e (.conjIntro g (.conjIntro deep ledger)))
    (updateLeaves A labels _ rows e)

def safetyFamily (A : F) : Family A where
  holds := safeguards A
  free := by
    intros
    repeat' first | apply QuantifierFree.conj | exact .eq _ _
  subst := by
    intros
    simp only [safeguards,stored,archives,Guard.valid,Deep.Saved.valid,Saved.valid,
      Store.config,ProofTree.config,Saved.config,Entries.allAt,leaves,Inspect.aligned,
      Deep.aligned,TreeCheck.aligned,Inputs.aligned,Inputs.passes,Inputs.bad,Inputs.bundle,
      board,view,pageAt,layer,loop,Birth.roof,Birth.born,contextAt,receiver,parameters,rest,
      mapped,indices,stackAt,data,count,dots,book,proofs,savedPackets,savedProofs,neg,push,
      Term.numeral,val,size,pair,fst,snd,Formula.subst,Term.subst_ternary,Term.subst_binary,
      Term.subst_unary,Term.subst_zero]
  grow := fun rows _ h hit e => saveChecks A rows h hit e

def safetyStart (A : F) (x k : Term n)
    (store : Proof Δ (Store.valid N p s log stack trees))
    (moved : Proof Δ (archives N p labels (post N s x k) log stack trees))
    (old : Proof Δ (Context.usable N p s log w (neg (goal A)) d c)) :
    Proof Δ ((safetyFamily A).joint (seed A w d c log stack trees) N p (mid N s x (lengthTwo k))
      (post N s x k) d w .zero labels) := by
  have e := start (Δ := Δ) A (seed A w d c log stack trees) N (mid N s x (lengthTwo k)) d w
  exact .conjIntro (beginVerified A x k store old) (.conjIntro (unpackArchives e moved)
    (seedLeaves A labels _ _ e))

end Minimum.Build

end Ledger
end Depth
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
