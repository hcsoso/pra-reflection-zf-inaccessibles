import TimeTravelZF.TripAgreementProofTreeDepthLedgerMinimumWhole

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

/-- Every append preserves the original rows too. The initial minimum
offer uses the premise in that context, alongside the new denial. -/
def oldRows (N p out z extra : Term n) :=
  Context.checks N p out (book z) (fst extra) (fst (snd extra))
    (fst (snd (snd extra))) (snd (snd (snd extra)))

def transferRows {l' y' a' b' c' : Term n}
    (l : Proof Δ (.eq log l')) (v : Proof Δ (.eq y y'))
    (e : Proof Δ (.eq a a')) (u : Proof Δ (.eq b b')) (z : Proof Δ (.eq c c'))
    (h : Proof Δ (Context.checks N p s l' y' a' b' c')) :
    Proof Δ (Context.checks N p s log y a b c) := by
  have len := mapOne Lists.size e
  have base := mapTwo .pairCode (mapTwo .pairCode (Proof.refl N)
    (mapTwo .pairCode (Proof.refl p) (mapTwo .pairCode (Proof.refl s) l))) v
  have q := Proof.conjRight h
  exact .conjIntro ((mapOne Lists.size u).eqTrans ((Proof.conjLeft h).eqTrans len.symmEq))
    (.conjIntro ((mapOne Lists.size z).eqTrans ((Proof.conjLeft q).eqTrans len.symmEq))
      ((mapTwo (Inputs.check (Inputs.inspect Context.test)) len
        (mapTwo .pairCode base (mapTwo .pairCode e (mapTwo .pairCode u z)))).eqTrans
          (.conjRight q)))

def retainFamily (A : F) : Family A where
  holds N p _ out _ _ _ z extra := oldRows N p out z extra
  free := by intros; exact .conj (.eq _ _) (.conj (.eq _ _) (.eq _ _))
  subst := by
    intros
    simp only [oldRows,book,Context.checks,Context.base,ProofTree.config,Inputs.aligned,
      Inputs.passes,Inputs.bad,Inputs.bundle,size,fst,snd,pair,Formula.subst,
      Term.subst_binary,Term.subst_unary,Term.subst_zero]
  grow := by
    intro m Γ N p b out d w j z extra t _ _ old _ e
    exact transferRows (Annotation.head (Annotation.head e)) (.refl _) (.refl _) (.refl _)
      (.refl _) (Move.append _ old)

def originalRows (A : F) (x k : Term n)
    (budget : Proof Δ (funds A N s w))
    (store : Proof Δ (Store.state N p s log stack trees w ctx xs ann refs ms cs))
    (denied : Proof Δ (mem ctx (neg (goal A)))) :
    let d := pick ctx xs (neg (goal A))
    let c := pick ctx cs (neg (goal A))
    let z := generation A N s x k d w c log stack trees
    Proof Δ (Context.checks N p (post N s x k) (book z) w ctx xs cs) := by
  let extra := pair w (pair ctx (pair xs cs))
  let d := pick ctx xs (neg (goal A))
  let c := pick ctx cs (neg (goal A))
  let b := mid N s x (lengthTwo k)
  let a := seed A w d c log stack trees
  have eq := Proof.refl (Δ := Δ) extra
  have y := Annotation.head eq
  have f := Annotation.head (Annotation.tail eq)
  have tail := Annotation.tail (Annotation.tail eq)
  have l := Annotation.head (Annotation.head (start (Δ := Δ) A a N b d w))
  have rows := Store.current store
  have base : Proof Δ ((retainFamily A).joint a N p b (post N s x k) d w .zero extra) :=
    .conjIntro (beginVerified A x k (.conjLeft (.conjRight store)) (Context.select rows denied))
      (transferRows l y f (Annotation.head tail) (Annotation.tail tail)
        (Move.draw x (.unary .succ k) rows))
  have h := (retainFamily A).through budget base (withinSelf _)
  exact transferRows (.refl _) y.symmEq f.symmEq (Annotation.head tail).symmEq
    (Annotation.tail tail).symmEq (.conjRight h)

def original (A : F) (x k : Term n)
    (budget : Proof Δ (funds A N s w))
    (store : Proof Δ (Store.state N p s log stack trees w ctx xs ann refs ms cs))
    (checks : Proof Δ (Ledger.checks labels N p s log stack trees ctx xs cs))
    (denied : Proof Δ (mem ctx (neg (goal A)))) :
    let d := pick ctx xs (neg (goal A))
    let c := pick ctx cs (neg (goal A))
    let z := generation A N s x k d w c log stack trees
    let out := post N s x k
    Proof Δ (.conj (Store.state N p out (book z) (savedPackets z) (savedProofs z) w ctx xs ann refs ms cs)
      (Ledger.checks (Support.Check.Origin.next labels (lengthTwo k)) N p out
        (book z) (savedPackets z) (savedProofs z) ctx xs cs)) := by
  have h := build A x k budget store checks denied
  have active := Proof.conjLeft h
  have rows := originalRows A x k budget store denied
  have link := Proof.conjRight (Proof.conjRight (Proof.conjRight store))
  have mirrors := Proof.conjRight (Proof.conjRight (Proof.conjLeft store))
  have checked := Proof.conjRight h
  have moved := Joint.advance checks x (lengthTwo k) (Store.current store)
  have base := Joint.book moved
  exact .conjIntro
    (.conjIntro (.conjIntro (.conjLeft (.conjLeft active)) (allPackets rows link mirrors))
      (.conjIntro (.conjLeft (.conjRight active)) (.conjIntro rows link)))
    (.conjIntro (.conjIntro (.conjLeft (Joint.guard checked)) (.conjRight (Joint.guard moved)))
      (.conjIntro (.conjIntro (.conjLeft (Joint.sound checked)) (.conjRight (Joint.sound moved)))
        (.conjIntro (State.sync base) (.conjIntro (State.boards base)
          (.conjIntro (State.saved (Joint.book checked)) (State.active base))))))

end Minimum.Build

end Ledger
end Depth
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
