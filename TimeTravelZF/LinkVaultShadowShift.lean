import TimeTravelZF.LinkVaultShadowRouteProof

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}


namespace TreeScan.Travel.Inputs.Archive.Links
open Script.Scan Anchor Lowering Exit Reindex Placement Funding Annotation
variable {s N g h x y t a b c d i j r u v z k m p l w pc xs arg ctx f batch out past book log refs ann orig kids : Term n}

namespace Cert
namespace Vault
variable {vault ident : Term n}
namespace Frozen
open Correspondence
local notation "numeric" => Library.Partial.Walk.code
namespace Shadow
variable {q e : Term n}
open Source.Quote Library.Encode
variable {A B : F} {Γ : Ctx}
def shift (σ : F → F) (same : ∀ A, Proof Δ (compatible (val (form A)) (val (form (σ A)))))
    (links : ∀ A, Proof Δ (Correspondence.agreement v w (val (form (σ A))) (val (form A))))
    {xs kids zs : Term n} (Γ : Ctx)
    (certs : Proof Δ (Cert.covers s g (val (Library.Encode.env Γ)) xs kids))
    (old : Proof Δ (covers w (val (Library.Encode.env Γ)) kids zs)) :
    Proof Δ (covers v (val (Library.Encode.env (Γ.map σ))) (Rows.updated σ Γ kids) zs) := by
  match Γ with
  | [] =>
    have zero := (mapOne Lists.size (Library.Encode.zero (Δ := Δ))).eqTrans sizeNil
    exact .conjIntro (.conjLeft old) (.conjIntro (.conjLeft (.conjRight old))
      ((mapTwo (Inputs.check (Inputs.inspect testRow)) zero (.refl _)).eqTrans (Inputs.empty _ _)))
  | A :: rest =>
    have eg := cons (Library.Encode.ident (Δ := Δ) (form A)) (Library.Encode.ident (Library.Encode.env rest))
    have eh := cons (Library.Encode.ident (Δ := Δ) (form (σ A)))
      (Library.Encode.ident (Library.Encode.env (rest.map σ)))
    have base := Rows.rewrite eg (.refl _) (.refl _) old
    have data := Rows.rewrite eg (.refl _) (.refl _) certs
    have ex := Rows.decompose (Proof.conjLeft data)
    have ec := Rows.decompose (Proof.conjLeft base)
    have ez := Rows.decompose (Proof.conjLeft (Proof.conjRight base))
    have parts := Rows.rewrite (.refl _) ec ez base
    have physicalRows := Rows.rewrite (.refl _) ex ec data
    have prev := get (firstRow parts)
    have now := Route.retype (Rows.certHead physicalRows) (same A) prev
    have head := change (Proof.symmEq (links A)) now
    have tail := shift σ same links rest (Rows.tail physicalRows) (Rows.tail parts)
    exact Rows.rewrite eh.symmEq (.refl _) ez.symmEq (add tail head)
termination_by structural Γ

variable {zs : Term n} {driver : Program 4}
def Checked.shift (old : Checked Δ driver p i g s x ctx pc w xs a book log refs kids vault zs)
    (same : Builds Δ (Library.Encode.env Γ) ctx) (σ : F → F)
    (sig : ∀ A, Proof Δ (compatible (val (form A)) (val (form (σ A)))))
    (links : ∀ A, Proof Δ (.eq (Library.Partial.label v 0 (σ A)) (Library.Partial.label w 0 A))) :
    Proof Δ (covers v (val (Library.Encode.env (Γ.map σ))) (Rows.updated σ Γ kids) zs) := by
  refine Shadow.shift σ sig ?_ Γ (Rows.rewrite same.symmEq (.refl _) (.refl _)
    old.guarded.state.live.certs) (Rows.rewrite same.symmEq (.refl _) (.refl _) old.labels)
  intro A
  exact (Library.Partial.Walk.codeEq _ _).eqTrans ((links A).eqTrans
    (Library.Partial.Walk.codeEq _ _).symmEq)
end Shadow
end Frozen
end Vault
end Cert

end TreeScan.Travel.Inputs.Archive.Links

end TimeTravelZF.Aux.Replay.Numeric.Internal
