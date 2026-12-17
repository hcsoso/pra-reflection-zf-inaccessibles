import TimeTravelZF.TripAgreementProofTreeDepthLedgerDynamicRows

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

namespace DynamicRows
open Cert.Retype (atPosition original)
variable {op : Program 2} {arg : Term n}

/-- The row transformer must preserve the pointer to the archived caller
and supply the lifted proof in the extended object environment. -/
def RowStep (Δ : List (Formula n)) (op : Program 2) (arg N p s log y a ctx xs cs : Term n) :=
  ∀ {P : Formula n} {j : Term n}, Proof (P :: Δ) (inRange ctx j) →
    Proof (P :: Δ) (Context.usable N p s log y (Env.get ctx j) (Env.get xs j) (Env.get cs j)) →
    Proof (P :: Δ) (.conj
      (Context.usable N p s log (Env.extended false y a) (.unary Commute.targetLift (Env.get ctx j))
        (Env.get xs j) (.binary op j arg))
      (.eq (pointer (.binary op j arg)) (pointer (Env.get cs j))))

def extend (old : Proof Δ (Store.state N p s log stack trees y ctx xs ann refs ms cs))
    (step : RowStep Δ op arg N p s log y a ctx xs cs) :
    Proof Δ (Store.state N p s log stack trees (Env.extended false y a)
      (imageOf Commute.targetLift ctx) xs ann refs ms (cells op arg ctx)) := by
  have base := Store.current old
  have act : Proof Δ (Context.checks N p s log (Env.extended false y a)
      (imageOf Commute.targetLift ctx) xs (cells op arg ctx)) :=
    transport base base (fun live row _ => Context.give (.conjLeft (step live row)))
  have link := packets (op := op) (arg := arg) base (.conjRight (.conjRight (.conjRight old)))
    (fun live row => .conjRight (step live row))
  have notes := Proof.conjRight (Proof.conjRight (Proof.conjLeft old))
  exact .conjIntro (.conjIntro (.conjLeft (.conjLeft old))
    (.conjIntro (ObjectLift.activeRows act link) (.conjIntro
      (Track.Batch.liftMirror (.conjLeft notes)) (Track.Batch.liftMirror (.conjRight notes)))))
    (.conjIntro (.conjLeft (.conjRight old)) (.conjIntro act link))

def witness (g : Term n)
    (old : Proof Δ (Store.state N p s log stack trees y ctx xs ann refs ms cs))
    (hit : Proof Δ (mem ctx (tagTerm 10 d)))
    (step : RowStep Δ op arg N p s log y (lhs (Exit.get ctx xs (tagTerm 10 d))) ctx xs cs) :
    let x := Exit.get ctx xs (tagTerm 10 d)
    let c := lhs (pick ctx cs (tagTerm 10 d))
    let z := pointer c
    Proof Δ (Store.state N p (output N s (Anchor.index s g) .one) log stack trees
      (Env.extended false y (lhs x)) (push d (imageOf Commute.targetLift ctx))
      (push (rhs x) xs) (push (noteAt z) ann) (push (refAt z) refs) (push z ms)
      (push c (cells op arg ctx))) := by
  have body := Proof.conjRight (Proof.conjRight (Reframe.openObject (Store.lookup old hit)))
  exact Store.advance _ .zero (Store.enter (extend old step) body)

end DynamicRows
end Ledger
end Depth
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
