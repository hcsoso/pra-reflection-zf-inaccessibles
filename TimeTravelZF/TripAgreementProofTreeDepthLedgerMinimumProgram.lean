import TimeTravelZF.TripAgreementProofTreeDepthLedgerMinimumExtend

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
namespace Build

/-- Log, current certificates, annotations and references, followed by the
current packets and the two parallel archives. -/
def pack (log cs ann refs ms stack trees : Term n) :=
  pair (pair log cs) (pair (pair ann refs) (pair ms (pair stack trees)))

def book (z : Term n) := fst (fst z)
def proofs (z : Term n) := snd (fst z)
def notes (z : Term n) := fst (fst (snd z))
def links (z : Term n) := snd (fst (snd z))
def packets (z : Term n) := fst (snd (snd z))
def savedPackets (z : Term n) := fst (snd (snd (snd z)))
def savedProofs (z : Term n) := snd (snd (snd (snd z)))

def seed (A : F) (w d c log stack trees : Term n) :=
  let t := pointer c
  pack log (push (rewritten (liftedGoal A) d (frame w .zero) c) .zero)
    (push (noteAt t) .zero) (push (refAt t) .zero)
    (push (packet (noteAt t) (refAt t) (images t)) .zero) stack trees

def update (A : F) (j z N b d w : Term n) :=
  let f := question A
  let ctx := contextAt A j
  let r := Links.ref (size (book z)) f ctx (notes z) (links z)
  let t := note N b d w j
  let m := Env.obj (savedFrame j w)
  let x := recordAt d (count b) w j
  let c := denialTree f x (frame w j) t r m
  let k := Term.unary .succ j
  pack (indexRow N b d w j (book z) f ctx (notes z) (links z))
    (snoc (retag (proofs z) w k) (rewritten (trial A j) x (frame w k) c))
    (snoc (notes z) t) (snoc (links z) r) (snoc (packets z) (packet t r m))
    (snoc (savedPackets z) (packets z)) (snoc (savedProofs z) (proofs z))

def body (A : F) : Term 7 :=
  update A (.var 0) (.var 1) (.var 3) (.var 4) (.var 5) (.var 6)

def program (A : F) : Program 6 := .recNat (.proj 0) (Test.term (body A))
def args (a N b d w : Term n) : Fin 5 → Term n :=
  Fin.cases a (Fin.cases N (Fin.cases b (Fin.cases d (Fin.cases w Fin.elim0))))
def run (A : F) (j a N b d w : Term n) :=
  Term.app (program A) (Fin.cases j (args a N b d w))

def start (A : F) (a N b d w : Term n) :
    Proof Δ (.eq (run A .zero a N b d w) a) :=
  (Proof.equation (.recZero (.proj 0) (Test.term (body A)) (args a N b d w))).eqTrans
    (.equation (.proj 0 _))

set_option maxHeartbeats 900000 in
theorem bodySubst (A : F) (σ : Fin 7 → Term n) :
    (body A).subst σ = update A (σ 0) (σ 1) (σ 3) (σ 4) (σ 5) (σ 6) := by
  simp only [body,update,pack,book,proofs,notes,links,packets,savedPackets,savedProofs,
    indexRow,Mixed.insert,Mixed.item,History.item,Links.record,Archive.Ledger.entry,Links.site,
    note,Annotation.encode,originAt,pageAt,layer,loop,Birth.mark,Birth.roof,Birth.born,
    Birth.fresh,Birth.newborn,Birth.flag,dot,indices,count,dots,recordAt,Travel.denial,Env.frozen,
    savedFrame,Env.packed,Env.obj,Env.nums,stackAt,data,plus,frame,Env.extended,contextAt,
    receiver,parameters,rest,question,trial,literal,Links.ref,retag,mapped,snoc,rewritten,
    denialTree,Cert.header,node,pointer,details,packet,noteAt,refAt,images,neg,push,joinCode,
    tagTerm,val,size,hd,fst,snd,pair,Term.numeral,Term.subst_ternary,Term.subst_binary,
    Term.subst_unary,Term.subst_one,Term.subst_zero,Term.subst]

def step (A : F) (j a N b d w : Term n) :
    Proof Δ (.eq (run A (.unary .succ j) a N b d w)
      (update A j (run A j a N b d w) N b d w)) := by
  let σ : Fin 7 → Term n := Fin.cases j (Fin.cases (run A j a N b d w) (args a N b d w))
  have e := Test.termEq (Δ := Δ) σ (body A)
  rw [bodySubst] at e
  exact (Proof.equation (.recSucc (.proj 0) (Test.term (body A)) (args a N b d w) j)).eqTrans e
end Build
end Minimum

end Ledger
end Depth
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
