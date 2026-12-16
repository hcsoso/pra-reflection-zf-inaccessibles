import TimeTravelZF.LinkVaultBookPack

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
namespace Rows
open Library.Encode Source.Quote

def updated (B : F → F) : Ctx → Term n → Term n
  | [], ks => ks
  | A :: rest, ks =>
    push (Retype.tree (hd ks) (val (form (B A)))) (updated B rest (tl ks))

/-- Visit actual rows in order. The lookup key of a repeated formula
does not determine the certificate stored at an earlier position. -/
def shift (B : F → F) (ok : ∀ A, Proof Δ (compatible (val (form A)) (val (form (B A)))))
    {xs a refs kids : Term n} (Γ : Ctx)
    (old : Pack Δ N p s log (val (Library.Encode.env Γ)) xs a refs kids) :
    Pack Δ N p s log (val (Library.Encode.env (Γ.map B))) xs a refs (updated B Γ kids) := by
  match Γ with
  | [] => exact old
  | A :: rest =>
    have fromEq := cons (Library.Encode.ident (Δ := Δ) (form A)) (Library.Encode.ident (Library.Encode.env rest))
    have toEq := cons (Library.Encode.ident (Δ := Δ) (form (B A)))
      (Library.Encode.ident (Library.Encode.env (rest.map B)))
    have parts := old.move fromEq (.refl _) (.refl _) (.refl _) (.refl _)
    have shifted := shift B ok rest parts.expose.drop
    exact (parts.restore shifted (ok A)).move toEq.symmEq (.refl _) (.refl _) (.refl _) (.refl _)
termination_by structural Γ
end Rows
end Vault
end Cert

end TreeScan.Travel.Inputs.Archive.Links

end TimeTravelZF.Aux.Replay.Numeric.Internal
