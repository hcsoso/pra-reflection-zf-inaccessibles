import TimeTravelZF.TripAgreementProofTreeDepthDeepPairs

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
namespace Deep
open Context (usable)
open Cert (sent)
open Cert.Vault.Correspondence (agreement)

def mapped {xs cs : Term n} (op : F → F) (v : Term n)
    (link : ∀ A, Proof Δ (compatible (val (form A)) (val (form (op A)))))
    (codes : ∀ A, Proof Δ (agreement v y (val (form (op A))) (val (form A))))
    (target : ∀ A {b d : Term n}, Proof Δ (usable N p s log y (val (form A)) b d) →
      Proof Δ (usable N p s log v (val (form (op A))) b
        (NumericLift.rebuild (op A) v b (Reframe.run y d))))
    (Γ : Ctx)
    (old : Proof Δ (Context.checks N p s log y (val (Library.Encode.env Γ)) xs cs))
    (guard : Proof Δ (aligned (val (Library.Encode.env Γ)) xs cs)) :
    Proof Δ (aligned (val (Library.Encode.env (Γ.map op))) xs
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
    have h := (testEq _ _ _).symmEq.eqTrans (Store.headRow check)
    have tail := mapped op v link codes target rest (Cert.Vault.Rows.tail parts) (Cert.Vault.Rows.tail check)
    have dest := target A head
    have eq := Cert.Vault.Frozen.codeEq (Proof.conjRight (Proof.conjRight dest)) (Proof.refl (val (form (op A))))
    exact Cert.Vault.Rows.rewrite eh.symmEq ex.symmEq (.refl _)
      (add tail (rebuild (Reframe.exactFrame head) (.conjLeft dest) (link A)
        ((codes A).symmEq.eqTrans eq) (reframe y (.conjLeft head) h)))
termination_by structural Γ

end Deep
end Depth
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
