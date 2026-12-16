import TimeTravelZF.TripAgreementProofTreeDepthLedgerMapped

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

def openObject (g : Term n) (same : Builds Δ (Library.Encode.env Γ) ctx)
    (old : Proof Δ (Store.state N p s log stack trees y ctx xs ann refs ms cs))
    (joint : Proof Δ (checks labels N p s log stack trees ctx xs cs))
    (hit : Proof Δ (mem ctx (tagTerm 10 d))) :
    let x := Exit.get ctx xs (tagTerm 10 d)
    let c := lhs (pick ctx cs (tagTerm 10 d))
    Proof Δ (checks (Support.Check.Origin.next labels .one) N p (output N s (index s g) .one)
      log stack trees (push d (val (Library.Encode.env (Γ.map F.lift)))) (push (rhs x) xs)
      (push c (ObjectLift.lifted y (lhs x) xs cs Γ))) := by
  have tree := Store.lookup old hit
  have body := Proof.conjRight (Proof.conjRight (Reframe.openObject tree))
  have book := Joint.book joint
  have kid := TreeCheck.unpackObject (Proof.conjLeft tree)
    (TreeCheck.select (State.active book) hit)
  have checked := Cert.Vault.Rows.rewrite same.symmEq (.refl _) (.refl _) (Store.current old)
  have prior := Cert.Vault.Rows.rewrite same.symmEq (.refl _) (.refl _) (State.active book)
  let a := lhs (Exit.get ctx xs (tagTerm 10 d))
  have lifted := Slots.mapped F.lift (Env.extended false y a)
    (fun A ⦃_ _⦄ => Slots.liftObj A a) Γ checked prior
  exact .conjIntro (Guard.objectWitness g same old (Joint.guard joint) hit)
    (.conjIntro (Deep.objectWitness same old (Joint.sound joint) hit)
      (State.plain (.conjIntro (State.sync book) (.conjIntro (State.boards book)
        (.conjIntro (State.saved book) (TreeCheck.add lifted kid)))) (index s g) .one
        (.conjLeft (Joint.guard joint))
        (Context.add (Store.current (ObjectLift.atObject _ same old)) body)))

def openNumber (g : Term n) (same : Builds Δ (Library.Encode.env Γ) ctx)
    (old : Proof Δ (Store.state N p s log stack trees y ctx xs ann refs ms cs))
    (joint : Proof Δ (checks labels N p s log stack trees ctx xs cs))
    (hit : Proof Δ (mem ctx (tagTerm 11 d))) :
    let x := Exit.get ctx xs (tagTerm 11 d)
    let c := lhs (pick ctx cs (tagTerm 11 d))
    Proof Δ (checks (Support.Check.Origin.next labels .one) N p (output N s (index s g) .one)
      log stack trees (push d (val (Library.Encode.env (Γ.map F.liftN)))) (push (rhs x) xs)
      (push c (NumericLift.lifted y (lhs x) xs cs Γ))) := by
  have tree := Store.lookup old hit
  have body := Proof.conjRight (Reframe.openNumber tree)
  have book := Joint.book joint
  have kid := TreeCheck.unpackNumber (Proof.conjLeft tree)
    (TreeCheck.select (State.active book) hit)
  have checked := Cert.Vault.Rows.rewrite same.symmEq (.refl _) (.refl _) (Store.current old)
  have prior := Cert.Vault.Rows.rewrite same.symmEq (.refl _) (.refl _) (State.active book)
  let a := lhs (Exit.get ctx xs (tagTerm 11 d))
  have lifted := Slots.mapped F.liftN (Env.extended true y a)
    (fun A ⦃_ _⦄ => Slots.liftNum A a) Γ checked prior
  exact .conjIntro (Guard.numericWitness g same old (Joint.guard joint) hit)
    (.conjIntro (Deep.numericWitness same old (Joint.sound joint) hit)
      (State.plain (.conjIntro (State.sync book) (.conjIntro (State.boards book)
        (.conjIntro (State.saved book) (TreeCheck.add lifted kid)))) (index s g) .one
        (.conjLeft (Joint.guard joint))
        (Context.add (Store.current (NumericLift.atNumber _ same old)) body)))

end Ledger
end Depth
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
