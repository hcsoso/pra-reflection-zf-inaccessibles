import TimeTravelZF.TripAgreementProofTreeDepthLedgerSealMarks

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


namespace Seal.Edges
variable {tape bound : Term n}
open Context (usable)
open Cert (sent)
open Cert.Vault.Correspondence (agreement)

def mapped {xs cs : Term n} (op : F → F) (v : Term n)
    (change : ∀ A {b d : Term n}, Proof Δ (valid N p s log y (val (form A)) b d) →
      Proof Δ (Physical.ok s d) →
      Proof Δ (Physical.ok s (NumericLift.rebuild (op A) v b d)))
    (Γ : Ctx)
    (old : Proof Δ (Context.checks N p s log y (val (Library.Encode.env Γ)) xs cs))
    (guard : Proof Δ (Physical.aligned s (val (Library.Encode.env Γ)) xs cs)) :
    Proof Δ (Physical.aligned s (val (Library.Encode.env (Γ.map op))) xs
      (NumericLift.mappedTrees op y v xs cs Γ)) := by
  match Γ with
  | [] => exact guard
  | A :: rest =>
    have eg := Library.Encode.cons (ident (Δ := Δ) (form A)) (ident (Library.Encode.env rest))
    have eh := Library.Encode.cons (ident (Δ := Δ) (form (op A))) (ident (Library.Encode.env (rest.map op)))
    have base := Cert.Vault.Rows.rewrite eg (.refl _) (.refl _) old
    have ex := Cert.Vault.Rows.decompose (Proof.conjLeft base)
    have ec := Cert.Vault.Rows.decompose (Proof.conjLeft (Proof.conjRight base))
    have parts := Cert.Vault.Rows.rewrite (.refl _) ex ec base
    have check := Cert.Vault.Rows.rewrite eg ex ec guard
    have head := Context.take (Store.headRow parts)
    have h := (Physical.testEq s _ _ _).symmEq.eqTrans (Store.headRow check)
    have tail := mapped op v change rest (Cert.Vault.Rows.tail parts) (Cert.Vault.Rows.tail check)
    exact Cert.Vault.Rows.rewrite eh.symmEq ex.symmEq (.refl _)
      (Physical.add tail (change A (Reframe.exactFrame head)
        (ReframeCheck.physical (.conjLeft head) h)))
termination_by structural Γ


def liftObj (A : F) (a : Term n) (old : Proof Δ (valid N p s log y (val (form A)) x c))
    (h : Proof Δ (Physical.ok s c)) :
    Proof Δ (Physical.ok s (NumericLift.rebuild A.lift (Env.extended false y a) x c)) := by
  have r := objects (Δ := Δ)  (N := N) (p := p) (s := s) (log := log) (x := x)
    (c := c) A (ObjectLift.liftBindings y a)
  rw [ObjectLift.identity] at r
  exact r old h

def liftNum (A : F) (a : Term n) (old : Proof Δ (valid N p s log y (val (form A)) x c))
    (h : Proof Δ (Physical.ok s c)) :
    Proof Δ (Physical.ok s (NumericLift.rebuild A.liftN (Env.extended true y a) x c)) := by
  have r := numbers (Δ := Δ)  (N := N) (p := p) (s := s) (log := log) (x := x)
    (c := c) A Signed.Term.var nextVar (Proof.conjLeft (Env.extendEq true y a)).symmEq
  rw [subN_id] at r
  exact r old h
end Seal.Edges


namespace Seal.Marks
variable {tape bound : Term n}
open Context (usable)
open Cert (sent)
open Cert.Vault.Correspondence (agreement)

def mapped {xs cs : Term n} (op : F → F) (v : Term n)
    (change : ∀ A {b d : Term n}, Proof Δ (valid N p s log y (val (form A)) b d) →
      Proof Δ (Seal.Tree.ok labels tape bound s d) →
      Proof Δ (Seal.Tree.ok labels tape bound s (NumericLift.rebuild (op A) v b d)))
    (Γ : Ctx)
    (old : Proof Δ (Context.checks N p s log y (val (Library.Encode.env Γ)) xs cs))
    (guard : Proof Δ (Seal.Tree.aligned labels tape bound s (val (Library.Encode.env Γ)) xs cs)) :
    Proof Δ (Seal.Tree.aligned labels tape bound s (val (Library.Encode.env (Γ.map op))) xs
      (NumericLift.mappedTrees op y v xs cs Γ)) := by
  match Γ with
  | [] => exact guard
  | A :: rest =>
    have eg := Library.Encode.cons (ident (Δ := Δ) (form A)) (ident (Library.Encode.env rest))
    have eh := Library.Encode.cons (ident (Δ := Δ) (form (op A))) (ident (Library.Encode.env (rest.map op)))
    have base := Cert.Vault.Rows.rewrite eg (.refl _) (.refl _) old
    have ex := Cert.Vault.Rows.decompose (Proof.conjLeft base)
    have ec := Cert.Vault.Rows.decompose (Proof.conjLeft (Proof.conjRight base))
    have parts := Cert.Vault.Rows.rewrite (.refl _) ex ec base
    have check := Cert.Vault.Rows.rewrite eg ex ec guard
    have head := Context.take (Store.headRow parts)
    have h := (Seal.Tree.testEq labels tape bound s _ _ _).symmEq.eqTrans (Store.headRow check)
    have tail := mapped op v change rest (Cert.Vault.Rows.tail parts) (Cert.Vault.Rows.tail check)
    exact Cert.Vault.Rows.rewrite eh.symmEq ex.symmEq (.refl _)
      (Seal.Tree.add tail (change A (Reframe.exactFrame head)
        (ReframeCheck.seals (.conjLeft head) h)))
termination_by structural Γ


def liftObj (A : F) (a : Term n) (old : Proof Δ (valid N p s log y (val (form A)) x c))
    (h : Proof Δ (Seal.Tree.ok labels tape bound s c)) :
    Proof Δ (Seal.Tree.ok labels tape bound s (NumericLift.rebuild A.lift (Env.extended false y a) x c)) := by
  have r := objects (Δ := Δ) (labels := labels) (tape := tape) (bound := bound) (N := N) (p := p) (s := s) (log := log) (x := x)
    (c := c) A (ObjectLift.liftBindings y a)
  rw [ObjectLift.identity] at r
  exact r old h

def liftNum (A : F) (a : Term n) (old : Proof Δ (valid N p s log y (val (form A)) x c))
    (h : Proof Δ (Seal.Tree.ok labels tape bound s c)) :
    Proof Δ (Seal.Tree.ok labels tape bound s (NumericLift.rebuild A.liftN (Env.extended true y a) x c)) := by
  have r := numbers (Δ := Δ) (labels := labels) (tape := tape) (bound := bound) (N := N) (p := p) (s := s) (log := log) (x := x)
    (c := c) A Signed.Term.var nextVar (Proof.conjLeft (Env.extendEq true y a)).symmEq
  rw [subN_id] at r
  exact r old h
end Seal.Marks
end Ledger
end Depth
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
