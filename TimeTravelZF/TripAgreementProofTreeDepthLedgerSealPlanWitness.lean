import TimeTravelZF.TripAgreementProofTreeDepthLedgerSealMapped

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
namespace Seal.LeftPlan
open Annotation (origin counter)
open Cert (sent)
variable {arg out tape bound e : Term n}
def openObject (g : Term n) (same : Builds Δ (Library.Encode.env Γ) ctx)
    (old : Proof Δ (Store.state N p s log stack trees y ctx xs ann refs ms cs))
    (allOk : Proof Δ (active labels tape N p s log stack trees ctx xs cs))
    (hit : Proof Δ (mem ctx (tagTerm 10 d))) :
    let x := Exit.get ctx xs (tagTerm 10 d)
    let c := lhs (pick ctx cs (tagTerm 10 d))
    Proof Δ (active (Support.Check.Origin.next labels .one) (Support.Check.Origin.next tape .one) N p (output N s (Anchor.index s g) .one)
      log stack trees (push d (val (Library.Encode.env (Γ.map F.lift)))) (push (rhs x) xs)
      (push c (ObjectLift.lifted y (lhs x) xs cs Γ))) := by
  have tree := Store.lookup old hit
  have body := Proof.conjRight (Proof.conjRight (Reframe.openObject tree))
  have base := Proof.conjLeft allOk
  have J := Proof.conjLeft base
  have G := Proof.conjLeft (Joint.guard J)
  have P := Proof.conjLeft (Proof.conjRight base)
  have S := Proof.conjLeft (Proof.conjRight allOk)
  have checked := Cert.Vault.Rows.rewrite same.symmEq (.refl _) (.refl _) (Store.current old)
  have rows := Context.add (Store.current (ObjectLift.atObject (lhs (Exit.get ctx xs (tagTerm 10 d))) same old)) body
  have kid := Physical.unpackObject (Proof.conjLeft tree)
    (Physical.select (Physical.State.active P) hit)
  have prior := Cert.Vault.Rows.rewrite same.symmEq (.refl _) (.refl _) (Physical.State.active P)
  let a := lhs (Exit.get ctx xs (tagTerm 10 d))
  have lifted := Edges.mapped F.lift (Env.extended false y a)
    (fun A ⦃_ _⦄ => Edges.liftObj A a) Γ checked prior
  have phys := Physical.State.advance
    (.conjIntro (Physical.State.board P) (.conjIntro (Physical.State.saved P) (Physical.add (f := d) lifted kid)))
    (Anchor.index s g) .zero G rows
  have kid := Seal.Tree.unpackObject (Proof.conjLeft tree)
    (Seal.Tree.select (Seal.State.active S) hit)
  have prior := Cert.Vault.Rows.rewrite same.symmEq (.refl _) (.refl _) (Seal.State.active S)
  let a := lhs (Exit.get ctx xs (tagTerm 10 d))
  have lifted := Marks.mapped F.lift (Env.extended false y a)
    (fun A ⦃_ _⦄ => Marks.liftObj A a) Γ checked prior
  have seals := Seal.State.plain
    (.conjIntro (Seal.State.sync S) (.conjIntro (Seal.State.saved S) (Tree.add (f := d) lifted kid)))
    (.conjIntro (Ledger.State.sync (Joint.book J)) (.conjIntro (Ledger.State.boards (Joint.book J))
      (.conjIntro (Ledger.State.saved (Joint.book J))
        (TreeCheck.add (Ledger.Slots.mapped F.lift (Env.extended false y a)
          (fun A ⦃_ _⦄ => Ledger.Slots.liftObj A a) Γ checked
          (Cert.Vault.Rows.rewrite same.symmEq (.refl _) (.refl _) (Ledger.State.active (Joint.book J))))
          (TreeCheck.unpackObject (.conjLeft tree)
            (TreeCheck.select (Ledger.State.active (Joint.book J)) hit)))))) G (Anchor.index s g) .one rows
  exact .conjIntro (.conjIntro (Ledger.openObject g same old J hit)
    (.conjIntro phys (SetLog.draw _ _ (blankDraw _ _) (.conjRight (.conjRight base)))))
    (.conjIntro seals (Pages.plain (.conjRight (.conjRight allOk)) _ _))

def openNumber (g : Term n) (same : Builds Δ (Library.Encode.env Γ) ctx)
    (old : Proof Δ (Store.state N p s log stack trees y ctx xs ann refs ms cs))
    (allOk : Proof Δ (active labels tape N p s log stack trees ctx xs cs))
    (hit : Proof Δ (mem ctx (tagTerm 11 d))) :
    let x := Exit.get ctx xs (tagTerm 11 d)
    let c := lhs (pick ctx cs (tagTerm 11 d))
    Proof Δ (active (Support.Check.Origin.next labels .one) (Support.Check.Origin.next tape .one) N p (output N s (Anchor.index s g) .one)
      log stack trees (push d (val (Library.Encode.env (Γ.map F.liftN)))) (push (rhs x) xs)
      (push c (NumericLift.lifted y (lhs x) xs cs Γ))) := by
  have tree := Store.lookup old hit
  have body := Proof.conjRight (Reframe.openNumber tree)
  have base := Proof.conjLeft allOk
  have J := Proof.conjLeft base
  have G := Proof.conjLeft (Joint.guard J)
  have P := Proof.conjLeft (Proof.conjRight base)
  have S := Proof.conjLeft (Proof.conjRight allOk)
  have checked := Cert.Vault.Rows.rewrite same.symmEq (.refl _) (.refl _) (Store.current old)
  have rows := Context.add (Store.current (NumericLift.atNumber (lhs (Exit.get ctx xs (tagTerm 11 d))) same old)) body
  have kid := Physical.unpackNumber (Proof.conjLeft tree)
    (Physical.select (Physical.State.active P) hit)
  have prior := Cert.Vault.Rows.rewrite same.symmEq (.refl _) (.refl _) (Physical.State.active P)
  let a := lhs (Exit.get ctx xs (tagTerm 11 d))
  have lifted := Edges.mapped F.liftN (Env.extended true y a)
    (fun A ⦃_ _⦄ => Edges.liftNum A a) Γ checked prior
  have phys := Physical.State.advance
    (.conjIntro (Physical.State.board P) (.conjIntro (Physical.State.saved P) (Physical.add (f := d) lifted kid)))
    (Anchor.index s g) .zero G rows
  have kid := Seal.Tree.unpackNumber (Proof.conjLeft tree)
    (Seal.Tree.select (Seal.State.active S) hit)
  have prior := Cert.Vault.Rows.rewrite same.symmEq (.refl _) (.refl _) (Seal.State.active S)
  let a := lhs (Exit.get ctx xs (tagTerm 11 d))
  have lifted := Marks.mapped F.liftN (Env.extended true y a)
    (fun A ⦃_ _⦄ => Marks.liftNum A a) Γ checked prior
  have seals := Seal.State.plain
    (.conjIntro (Seal.State.sync S) (.conjIntro (Seal.State.saved S) (Tree.add (f := d) lifted kid)))
    (.conjIntro (Ledger.State.sync (Joint.book J)) (.conjIntro (Ledger.State.boards (Joint.book J))
      (.conjIntro (Ledger.State.saved (Joint.book J))
        (TreeCheck.add (Ledger.Slots.mapped F.liftN (Env.extended true y a)
          (fun A ⦃_ _⦄ => Ledger.Slots.liftNum A a) Γ checked
          (Cert.Vault.Rows.rewrite same.symmEq (.refl _) (.refl _) (Ledger.State.active (Joint.book J))))
          (TreeCheck.unpackNumber (.conjLeft tree)
            (TreeCheck.select (Ledger.State.active (Joint.book J)) hit)))))) G (Anchor.index s g) .one rows
  exact .conjIntro (.conjIntro (Ledger.openNumber g same old J hit)
    (.conjIntro phys (SetLog.draw _ _ (blankDraw _ _) (.conjRight (.conjRight base)))))
    (.conjIntro seals (Pages.plain (.conjRight (.conjRight allOk)) _ _))

end Seal.LeftPlan
end Ledger
end Depth
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
