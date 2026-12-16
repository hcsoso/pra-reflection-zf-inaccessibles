import TimeTravelZF.TripAgreementProofTreeDepthLedgerMinimumOwners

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

def snocLaw (op : Program 2) : Travel.Law where
  claim g x p := .eq (mapped op (snoc g x) p) (snoc (mapped op g p) (.binary op x p))
  free _ _ _ := .eq _ _
  subst := by intros; simp only [Formula.subst,mapped,snoc,push,Term.subst_binary,Term.subst_zero]

def snocRules (op : Program 2) : (snocLaw op).Rules where
  nil x p := by
    refine (mapTwo (Lists.transform op) (snocNil x) (.refl _)).eqTrans ?_
    refine (mappedCons op x .zero p).eqTrans ?_
    exact (mapTwo .nodeCode (.refl _) (mappedNil op p)).eqTrans
      (((mapTwo Arithmetic.Program.Batch.extend (.refl _) (mappedNil op p)).eqTrans
        (snocNil _)).symmEq)
  cons := by
    intro n Γ a g x p ih
    refine (mapTwo (Lists.transform op) (snocCons a g x) (.refl _)).eqTrans ?_
    refine (mappedCons op a _ p).eqTrans ?_
    exact (mapTwo .nodeCode (.refl _) ih).eqTrans
      (((mapTwo Arithmetic.Program.Batch.extend (.refl _) (mappedCons op a g p)).eqTrans
        (snocCons _ _ _)).symmEq)

def nextContext (A : F) (j : Term n) :
    Proof Δ (.eq (contextAt A (.unary .succ j)) (snoc (contextAt A j) (neg (trial A j)))) := by
  have map := (snocLaw entryCode).prove (Δ := Δ) (snocRules _) (indices j) j (parameters A)
  have eq := (mapTwo (Lists.transform entryCode) (rangeNext j) (.refl (parameters A))).eqTrans map
  have next := eq.eqTrans (mapTwo Arithmetic.Program.Batch.extend
    (mapTwo .nodeCode (entryEq A j) (.refl _)) (.refl _))
  exact (mapTwo .nodeCode (.refl _) next).eqTrans (snocCons _ _ _).symmEq

def getKept (b : Term n) (pos : Proof Δ (inRange g i)) :
    Proof Δ (.eq (Env.get g i) (Env.get (snoc g b) i)) :=
  (Inputs.value (Birth.keep b (Inputs.available pos))).symmEq

def getFinal (b : Term n) (len : Proof Δ (.eq (size g) i)) :
    Proof Δ (.eq b (Env.get (snoc g b) i)) :=
  (Inputs.value ((mapTwo Lists.lookup (.refl _) len.symmEq).eqTrans (Birth.last g b))).symmEq

/-- Preserve all previous tests at their old indices, then check the last
slot. The length for the prefix test is the old length. -/
def appendAligned {op : Program 2} (old : Proof Δ (Inputs.aligned op s g xs cs))
    (last : Proof Δ (Inputs.row op s f x c)) :
    Proof Δ (Inputs.aligned op s (snoc g f) (snoc xs x) (snoc cs c)) := by
  have len := Proof.conjLeft old
  have trees := Proof.conjLeft (Proof.conjRight old)
  have sz := Birth.length (Δ := Δ) g f
  have lastRow := Inputs.change (getFinal f (.refl (size g))) (getFinal x len) (getFinal c trees) last
  let cfg := bundle s (snoc g f) (snoc xs x) (snoc cs c)
  have fresh : Proof Δ (Inputs.ok (Inputs.inspect op) (size g) cfg) :=
    (Inputs.inspectEq _ _ _ _ _ _).eqTrans lastRow
  refine .conjIntro ((Birth.length _ _).eqTrans ((mapOne .succ len).eqTrans sz.symmEq))
    (.conjIntro ((Birth.length _ _).eqTrans ((mapOne .succ trees).eqTrans sz.symmEq))
      ((mapTwo (Inputs.check (Inputs.inspect op)) sz (.refl cfg)).eqTrans
        ((Inputs.yes fresh).eqTrans (Inputs.certify (.impIntro ?_)))))
  let i := Inputs.witness (Inputs.inspect op) (size g) cfg
  have pos : Proof (inRange g i :: Δ) (inRange g i) := assumeEq
  have px := replaceBound (PRA.under _ len.symmEq) (.refl _) pos
  have pc := replaceBound (PRA.under _ trees.symmEq) (.refl _) pos
  exact (Inputs.inspectEq _ _ _ _ _ _).eqTrans (Inputs.change (getKept f pos)
    (getKept x px) (getKept c pc) (Inputs.atRow (PRA.under _ old) pos))

def advanceRows (A : F) (k : Term n)
    (old : Proof Δ (Context.checks N p s log (frame w j) (contextAt A j) (stackAt d b w j) cs))
    (fresh : Proof Δ (Context.usable N p s log (frame w j) (neg (question A)) (recordAt d b w j) c)) :
    Proof Δ (Context.checks N p s log (frame w k) (contextAt A (.unary .succ j))
      (stackAt d b w (.unary .succ j))
      (snoc (retag cs w k) (rewritten (trial A j) (recordAt d b w j) (frame w k) c))) :=
  castRows (nextContext A j) (appendStack d b w j)
    (appendAligned (moveRows A k old)
      (Context.give (Context.useExact (.conjLeft (saveEarlier A .zero k fresh)))))


def growOnDraw (A : F) (p s x d w log ann refs cs : Term n)
    (lt : Proof Δ (Internal.lower (.unary .succ k) (.unary .succ j)))
    (paid : Proof Δ (Internal.lower N (Funding.required (goal A))))
    (early : Proof Δ (Env.live (count s) (Env.obj w)))
    (bound : Proof Δ (Internal.lower (size (Env.obj w)) (.numeral (lowerBody A).obj)))
    (live : Proof Δ (Store.live s w))
    (old : Proof Δ (Context.checks N p (post N s x k) log (frame w j) (contextAt A j)
      (stackAt d (count (mid N s x (lengthTwo k))) w j) cs)) :
    let b := mid N s x (lengthTwo k)
    let z := recordAt d (count b) w j
    let f := question A
    let ctx := contextAt A j
    let tree := denialTree f z (frame w j) (note N b d w j) (Links.ref (size log) f ctx ann refs)
      (Env.obj (savedFrame j w))
    let next := Term.unary .succ j
    Proof Δ (Context.checks N p (post N s x k) (indexRow N b d w j log f ctx ann refs)
      (frame w next) (contextAt A next) (stackAt d (count b) w next)
      (snoc (retag cs w next) (rewritten (trial A j) z (frame w next) tree))) :=
  advanceRows A (.unary .succ j) (Move.append _ old)
    (Context.useExact (.conjLeft
      (checkedAt A .zero p s x d w log (contextAt A j) ann refs lt paid early bound live)))

end Minimum

end Ledger
end Depth
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
