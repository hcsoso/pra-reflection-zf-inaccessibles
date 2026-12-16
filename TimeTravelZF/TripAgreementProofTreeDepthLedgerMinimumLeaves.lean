import TimeTravelZF.TripAgreementProofTreeDepthLedgerMinimumPageArchive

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

/-- These tests inspect the proof tree itself. A denial has no positive
atomic evidence to discharge, regardless of the caller's number slot. -/
def LeafTest (op : Program 2) (u : Term n) :=
  ∀ {Γ : List (Formula n)} (a b f x y c : Term n),
    Proof Γ (Inputs.row op u a b (rewritten f x y c))

def inspectLeaf (s : Term n) : LeafTest Inspect.test s := by
  intro Γ a b f x y c
  exact (Inspect.testEq _ _ _ _).eqTrans
    (Inspect.leaf (q := 8) (by decide) (Atomic.other (by decide) (by decide) (by decide) (by decide)))

def deepLeaf : LeafTest (n := n) Deep.test .zero := by
  intro Γ a b f x y c
  exact (Deep.testEq _ _ _).eqTrans (Deep.leaf (q := 8) (by decide) (Truth.denial y f x))

def ledgerLeaf (labels s : Term n) : LeafTest TreeCheck.test (pair labels s) := by
  intro Γ a b f x y c
  exact (TreeCheck.testEq _ _ _ _ _).eqTrans (TreeCheck.leaf (q := 8) (by decide)
    (TreeCheck.other (by decide) (by decide) (by decide) (by decide) (by decide)))

def castList {op : Program 2} {a' b' c' : Term n} (e : Proof Δ (.eq a a'))
    (l : Proof Δ (.eq b b')) (v : Proof Δ (.eq c c')) (h : Proof Δ (aligned op u a' b' c')) :
    Proof Δ (aligned op u a b c) := by
  have len := mapOne Lists.size e
  have q := Proof.conjRight h
  exact .conjIntro ((mapOne Lists.size l).eqTrans ((Proof.conjLeft h).eqTrans len.symmEq))
    (.conjIntro ((mapOne Lists.size v).eqTrans ((Proof.conjLeft q).eqTrans len.symmEq))
      ((mapTwo (Inputs.check (Inputs.inspect op)) len
        (mapTwo .pairCode (.refl _) (mapTwo .pairCode e (mapTwo .pairCode l v)))).eqTrans
          (.conjRight q)))

def retagLeaves {op : Program 2} (test : LeafTest op u) (w j : Term n)
    (rows : Proof Δ (Context.checks N p s log y ctx xs cs)) :
    Proof Δ (aligned op u ctx xs (retag cs w j)) := by
  have len := Proof.conjLeft (Proof.conjRight rows)
  have sz := Proof.conjRight ((sizeLaw replaceCode).prove (Δ := Δ) (sizeRules _) cs .zero (frame w j))
  refine Inputs.build (.conjLeft rows) (sz.eqTrans len) (.impIntro ?_)
  let i := Inputs.witness (Inputs.inspect op) (size ctx) (bundle u ctx xs (retag cs w j))
  have pos : Proof (inRange ctx i :: Δ) (inRange ctx i) := assumeEq
  have cp := Inputs.available (replaceBound (PRA.under _ len.symmEq) (.refl _) pos)
  have get := Inputs.value (mappedSlot replaceCode (frame w j) cp)
  exact Inputs.change (.refl _) (.refl _) (get.eqTrans (replaceEq _ _)).symmEq
    (test _ _ _ _ _ _)

def leaves (A : F) (labels s b d w j z : Term n) :=
  let ctx := contextAt A j
  let xs := stackAt d (count b) w j
  Formula.conj (Inspect.aligned s ctx xs (proofs z))
    (.conj (Deep.aligned ctx xs (proofs z)) (TreeCheck.aligned labels s ctx xs (proofs z)))

def seedTest {op : Program 2} (test : LeafTest op u) (A : F) (b : Term n)
    (e : Proof Δ (.eq z (seed A w d c log stack trees))) :
    Proof Δ (aligned op u (contextAt A .zero) (stackAt d (count b) w .zero) (proofs z)) :=
  castList (zeroContext A) (startStack _ _ _) (Annotation.tail (Annotation.head e))
    (Inputs.extend (Inputs.initial _ _) (test _ _ _ _ _ _))

def updateTest {op : Program 2} (test : LeafTest op u) (A : F)
    (h : Proof Δ (atPage A N p b s d w j z))
    (e : Proof Δ (.eq t (update A j z N b d w))) :
    Proof Δ (aligned op u (contextAt A (.unary .succ j)) (stackAt d (count b) w (.unary .succ j))
      (proofs t)) :=
  castList (nextContext A j) (appendStack _ _ _ _) (Annotation.tail (Annotation.head e))
    (appendAligned (retagLeaves test w (.unary .succ j) h) (test _ _ _ _ _ _))

def seedLeaves (A : F) (labels s b : Term n)
    (e : Proof Δ (.eq z (seed A w d c log stack trees))) :
    Proof Δ (leaves A labels s b d w .zero z) :=
  .conjIntro (seedTest (inspectLeaf s) A b e)
    (.conjIntro (seedTest deepLeaf A b e) (seedTest (ledgerLeaf labels s) A b e))

def updateLeaves (A : F) (labels out : Term n) (h : Proof Δ (atPage A N p b s d w j z))
    (e : Proof Δ (.eq t (update A j z N b d w))) :
    Proof Δ (leaves A labels out b d w (.unary .succ j) t) :=
  .conjIntro (updateTest (inspectLeaf out) A h e)
    (.conjIntro (updateTest deepLeaf A h e) (updateTest (ledgerLeaf labels out) A h e))

end Minimum.Build

end Ledger
end Depth
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
