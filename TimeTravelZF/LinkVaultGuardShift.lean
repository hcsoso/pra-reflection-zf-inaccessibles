import TimeTravelZF.LinkVaultGuardMove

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
open Source.Quote Library.Encode
variable {Γ H : Ctx} {A B : F}
def other {j : Nat} {q : Program 2}
    (tag : Proof Δ (.eq (hd (val (fixed j q))) (.numeral 8))) (ne : j ≠ 8)
    {R : Formula n} : Proof Δ R := by
  have e := Library.Encode.tag (Δ := Δ) j (Library.Encode.ident q)
  exact .absurd (.impElim (Anchor.distinct j 8 ne)
    ((headEq _ _).symmEq.eqTrans ((mapOne .leftCode (mapOne .pred e)).symmEq.eqTrans tag)))

def shiftOne (σ : F → F) (comm : ∀ A, σ (.neg A) = .neg (σ A))
    (same : ∀ A, Proof Δ (compatible (val (form A)) (val (form (σ A)))))
    (links : ∀ A, Proof Δ (agreement v w (val (form (σ A))) (val (form A))))
    (A : F) (ok : Proof Δ (row test w (val (form A)) t r)) :
    Proof Δ (row test v (val (form (σ A))) t r) := by
  have h := Proof.conjLeft (weak (same A))
  refine give (.impIntro ?_)
  let P := Formula.eq (hd (val (form (σ A)) : Term n)) (.numeral 8)
  have eq := (PRA.under P h).eqTrans assumeEq
  have old := Proof.impElim (PRA.under P (take ok)) eq
  cases A
  case neg B =>
    have body (D : F) : Proof Δ (.eq (tl (val (form (.neg D)))) (val (form D))) :=
      (mapOne .rightCode (mapOne .pred (Library.Encode.tag 8 (Library.Encode.ident (form D))))).eqTrans
        (tailEq _ _)
    have src := codeEq (w := w) (v := w) (.refl _) (body B)
    have dst := codeEq (w := v) (v := v) (.refl _) (body (σ B))
    have both := dst.eqTrans ((links B).eqTrans src.symmEq)
    have result := (PRA.under P both).eqTrans old
    unfold P at result
    rw [comm] at result ⊢
    exact result
  all_goals
    simp only [form] at eq
    exact other eq (by decide)

def shift (σ : F → F) (comm : ∀ A, σ (.neg A) = .neg (σ A))
    (same : ∀ A, Proof Δ (compatible (val (form A)) (val (form (σ A)))))
    (links : ∀ A, Proof Δ (agreement v w (val (form (σ A))) (val (form A))))
    {a refs : Term n} (Γ : Ctx)
    (old : Proof Δ (aligned test w (val (Library.Encode.env Γ)) a refs)) :
    Proof Δ (aligned test v (val (Library.Encode.env (Γ.map σ))) a refs) := by
  match Γ with
  | [] =>
    have z := (mapOne Lists.size (Library.Encode.zero (Δ := Δ))).eqTrans sizeNil
    exact .conjIntro (.conjLeft old) (.conjIntro (.conjLeft (.conjRight old))
      ((mapTwo (Inputs.check (Inputs.inspect test)) z (.refl _)).eqTrans (Inputs.empty _ _)))
  | A :: rest =>
    have eg := cons (Library.Encode.ident (Δ := Δ) (form A)) (Library.Encode.ident (Library.Encode.env rest))
    have eh := cons (Library.Encode.ident (Δ := Δ) (form (σ A)))
      (Library.Encode.ident (Library.Encode.env (rest.map σ)))
    have base := Rows.rewrite eg (.refl _) (.refl _) old
    have ea := Rows.decompose (Proof.conjLeft base)
    have er := Rows.decompose (Proof.conjLeft (Proof.conjRight base))
    have parts := Rows.rewrite (.refl _) ea er base
    have head := shiftOne σ comm same links A (firstRow parts)
    have tail := shift σ comm same links rest (Rows.tail parts)
    exact Rows.rewrite eh.symmEq ea.symmEq er.symmEq (Inputs.extend tail head)
termination_by structural Γ
end Frozen
end Vault
end Cert

end TreeScan.Travel.Inputs.Archive.Links

end TimeTravelZF.Aux.Replay.Numeric.Internal
