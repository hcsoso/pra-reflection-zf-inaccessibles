import TimeTravelZF.TripAgreementProofTreeDepthLedgerMinimumContext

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

def liftedGoal (A : F) : Term n := val (form (Aux.leastNumber A).liftN)

def receiverLink (A : F) (w j : Term n) :
    Proof Δ (Cert.Vault.Correspondence.agreement (frame w j) w (liftedGoal A) (goal A)) :=
  (Library.Partial.Walk.codeEq _ _).eqTrans
    ((Library.Partial.numberLift w j (Aux.leastNumber A)).eqTrans
      ((Library.Partial.Walk.codeEq w (Aux.leastNumber A)).symmEq.eqTrans
        (mapTwo (Library.Partial.Walk.run true) (goalEq A) (.refl _))))

def receiverShape (A : F) : Proof Δ (compatible (goal A) (liftedGoal A)) :=
  Links.join (Links.formulaEq (goalEq A).symmEq) (Signature.numbers (Aux.leastNumber A) nextVar)

def liftReceiver {m : Term n} (A : F) (j : Term n)
    (call : Proof Δ (Track.caller N p s log f d t r v m (goal A) w (Env.obj w))) :
    Proof Δ (Track.caller N p s log f d t r v m (liftedGoal A) (frame w j) (Env.obj (frame w j))) := by
  have data := Proof.conjRight call
  have E := Proof.conjRight data
  have V := Numerical.bothTests (Aux.leastNumber A) nextVar
    (Track.Batch.changeRight (goalEq A).symmEq (Proof.conjRight E))
  have obj := Proof.conjLeft (Env.extendEq (Δ := Δ) true w j)
  exact .conjIntro (.conjLeft call) (.conjIntro (Links.join (.conjLeft data) (receiverShape A))
    (.conjIntro ((Proof.conjLeft E).eqTrans (receiverLink A w j).symmEq)
      (.conjIntro (ObjectWalk.Pass.bindings (.refl _) obj (.conjLeft V))
        (ObjectWalk.Pass.bindings (.refl _) (mapTwo (Lists.transform (.proj 1)) obj (.refl .one))
          (.conjRight V)))))

def lowerReceiver {m : Term n} (A : F)
    (call : Proof Δ (Track.caller N p s log f d t r v m (liftedGoal A) (frame w j) (Env.obj (frame w j)))) :
    Proof Δ (Track.caller N p s log f d t r v m (goal A) w (Env.obj w)) := by
  have data := Proof.conjRight call
  have E := Proof.conjRight data
  have V := Track.Batch.changeRight (goalEq A)
    (NumericLift.inverseTests (Aux.leastNumber A) nextVar (Proof.conjRight E))
  have obj := (Proof.conjLeft (Env.extendEq (Δ := Δ) true w j)).symmEq
  exact .conjIntro (.conjLeft call) (.conjIntro (Links.join (.conjLeft data)
    (Signature.reverse (receiverShape A))) (.conjIntro
    ((Proof.conjLeft E).eqTrans (receiverLink A w j))
      (.conjIntro (ObjectWalk.Pass.bindings (.refl _) obj (.conjLeft V))
        (ObjectWalk.Pass.bindings (.refl _) (mapTwo (Lists.transform (.proj 1)) obj (.refl .one))
          (.conjRight V)))))

def sizeContext (A : F) (j : Term n) :
    Proof Δ (.eq (size (contextAt A j)) (.unary .succ j)) := by
  have len := Proof.conjRight ((sizeLaw entryCode).prove (Δ := Δ) (sizeRules _) (indices j)
    .zero (parameters A))
  exact (sizeCons _ _).eqTrans (mapOne .succ (len.eqTrans (rangeSize j)))

def zeroContext (A : F) :
    Proof Δ (.eq (contextAt A .zero) (push (receiver A) .zero)) := by
  have e : Proof Δ (.eq (indices .zero) .zero) := .equation (.recZero (.zero 0) Grid.addLast Fin.elim0)
  exact mapTwo .nodeCode (.refl _) ((mapTwo (Lists.transform entryCode) e (.refl _)).eqTrans
    (mappedNil _ _))

def castRows {a' b' : Term n} (e : Proof Δ (.eq a a')) (h : Proof Δ (.eq b b'))
    (rows : Proof Δ (Context.checks N p s log y a' b' cs)) :
    Proof Δ (Context.checks N p s log y a b cs) := by
  have len := mapOne Lists.size e
  have data := Proof.conjRight rows
  exact .conjIntro ((mapOne Lists.size h).eqTrans ((Proof.conjLeft rows).eqTrans len.symmEq))
    (.conjIntro ((Proof.conjLeft data).eqTrans len.symmEq)
      ((mapTwo (Inputs.check (Inputs.inspect Context.test)) len
        (mapTwo .pairCode (.refl _) (mapTwo .pairCode e (mapTwo .pairCode h (.refl _))))).eqTrans
          (.conjRight data)))

def startRows (A : F) (b j : Term n)
    (old : Proof Δ (Context.usable N p s log w (neg (goal A)) d c)) :
    Proof Δ (Context.checks N p s log (frame w j) (contextAt A .zero) (stackAt d b w .zero)
      (push (rewritten (liftedGoal A) d (frame w j) c) .zero)) :=
  castRows (zeroContext A) (startStack d b w)
    (Context.add (Context.empty _ _ _ _ _)
      (Context.useExact (.conjLeft (fromCaller .zero (liftReceiver A j (Context.call old))))))

def readReceiver (A : F) (labels : Term n)
    (rows : Proof Δ (Context.checks N p s log (frame w j) (contextAt A k) xs cs))
    (slot : Proof Δ (Travel.slot xs .zero d)) :
    Proof Δ (checked labels N p s log w (neg (goal A)) d
      (rewritten (goal A) d w (Env.get cs .zero))) :=
  fromCaller labels (lowerReceiver A (Context.call (indexed rows (lookupFirst _ _) slot)))

end Minimum

end Ledger
end Depth
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
