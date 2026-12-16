import TimeTravelZF.TripAgreementProofTreeDepthLedgerMinimumPageStep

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

def atPage (A : F) (N p b out d w j z : Term n) :=
  Context.checks N p (board N b out j) (book z) (frame w j)
    (contextAt A j) (stackAt d (count b) w j) (proofs z)

def stage (A : F) (a N p b out d w j : Term n) :=
  atPage A N p b out d w j (run A j a N b d w)

def unpackRows {l' cs' : Term n}
    (e : Proof Δ (.eq z (pair (pair l' cs') r)))
    (h : Proof Δ (Context.checks N p s l' y ctx xs cs')) :
    Proof Δ (Context.checks N p s (book z) y ctx xs (proofs z)) := by
  have logEq := Annotation.head (Annotation.head e)
  have treeEq := Annotation.tail (Annotation.head e)
  have base := mapTwo .pairCode (mapTwo .pairCode (Proof.refl (Δ := Δ) N)
    (mapTwo .pairCode (Proof.refl p) (mapTwo .pairCode (Proof.refl s) logEq))) (Proof.refl y)
  have cfg := mapTwo .pairCode base
    (mapTwo .pairCode (Proof.refl ctx) (mapTwo .pairCode (Proof.refl xs) treeEq))
  exact .conjIntro (.conjLeft h)
    (.conjIntro ((mapOne Lists.size treeEq).eqTrans (.conjLeft (.conjRight h)))
      ((mapTwo (Inputs.check (Inputs.inspect Context.test)) (.refl _) cfg).eqTrans
        (.conjRight (.conjRight h))))

def firstStage (A : F) (x k stack trees : Term n)
    (old : Proof Δ (Context.usable N p s log w (neg (goal A)) d c)) :
    Proof Δ (stage A (seed A w d c log stack trees) N p (mid N s x (lengthTwo k))
      (post N s x k) d w .zero) :=
  unpackRows (start A (seed A w d c log stack trees) N (mid N s x (lengthTwo k)) d w)
    (openPage x (lengthTwo k) (startRows A _ .zero old))

def funds (A : F) (N s w : Term n) :=
  Formula.conj (Internal.lower N (Funding.required (goal A)))
    (.conj (Env.live (count s) (Env.obj w))
      (.conj (Internal.lower (size (Env.obj w)) (.numeral (lowerBody A).obj)) (Store.live s w)))

def nextStage (A : F)
    (lt : Proof Δ (Internal.lower (.unary .succ k) (.unary .succ j)))
    (budget : Proof Δ (funds A N s w))
    (old : Proof Δ (stage A a N p (mid N s x (lengthTwo k)) (post N s x k) d w j)) :
    Proof Δ (stage A a N p (mid N s x (lengthTwo k)) (post N s x k) d w (.unary .succ j)) := by
  let b := mid N s x (lengthTwo k)
  let z := run A j a N b d w
  have H := Proof.conjRight budget
  have K := Proof.conjRight H
  exact unpackRows (step A j a N b d w)
    (growOnPage A p s x d w (book z) (notes z) (links z) (proofs z) lt
      (.conjLeft budget) (.conjLeft H) (.conjLeft K) (.conjRight K) old)

theorem substRun {m : Nat} (A : F) (j a N b d w : Term n) (σ : Fin n → Term m) :
    (run A j a N b d w).subst σ =
      run A (j.subst σ) (a.subst σ) (N.subst σ) (b.subst σ) (d.subst σ) (w.subst σ) := by
  unfold run
  rw [Term.subst]
  congr 1
  funext i
  refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_
    (Fin.cases ?_ (fun i => Fin.elim0 i)))))) i <;> rfl

theorem substStage {m : Nat} (A : F) (a N p b out d w j : Term n) (σ : Fin n → Term m) :
    (stage A a N p b out d w j).subst σ =
      stage A (a.subst σ) (N.subst σ) (p.subst σ) (b.subst σ) (out.subst σ)
        (d.subst σ) (w.subst σ) (j.subst σ) := by
  simp only [stage,atPage,Context.checks,Inputs.aligned,Inputs.passes,Inputs.bad,Inputs.bundle,
    Context.base,ProofTree.config,board,view,pageAt,layer,loop,Birth.roof,Birth.born,frame,Env.extended,
    contextAt,receiver,parameters,rest,mapped,indices,stackAt,data,count,dots,book,proofs,
    neg,push,Term.numeral,val,size,pair,fst,snd,Formula.subst,substRun,Term.subst_ternary,
    Term.subst_binary,Term.subst_unary,Term.subst_zero]

theorem riseFunds (A : F) (N s w : Term n) :
    (funds A N s w).weaken = funds A (rise N) (rise s) (rise w) := by
  have num (k : Nat) : rise (Term.numeral (n := n) k) = Term.numeral k := by
    induction k with
    | zero => simp only [rise,Term.numeral,Term.rename_zero]
    | succ k ih => simp only [rise,Term.numeral,Term.rename_unary] at ih ⊢; rw [ih]
  unfold rise at num
  simp only [funds,Internal.lower,Funding.required,goal,tagTerm,val,Env.live,Env.peak,Env.obj,
    count,dots,Store.live,Rows.done,Rows.positions,Inputs.aligned,Inputs.passes,Inputs.bad,
    Inputs.bundle,size,fst,snd,pair,Formula.weaken,Formula.rename,rise,num,
    Term.rename_unary,Term.rename_binary,Term.rename_zero]

end Minimum.Build

end Ledger
end Depth
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
