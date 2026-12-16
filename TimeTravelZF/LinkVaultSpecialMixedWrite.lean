import TimeTravelZF.LinkVaultSpecialMixedRestore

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
namespace Special
variable {frame deps kind key : Term n}
namespace Mixed
variable {gate : Program 1} {zs shelf : Term n}
variable (old : Saved Δ gate N p s book log vault shelf)
include old

def Saved.cut (g pc : Term n)
    (ok : Proof Δ (provesAt Library.rule l (push f ctx)))
    (rows : Proof Δ (Archive.env N p s ctx xs a))
    (links : Proof Δ (availableNow log ctx a refs))
    (nums : Proof Δ (Frozen.live w ctx a refs))
    (certs : Proof Δ (Cert.covers (world N p s) (scope log) ctx xs kids))
    (marks : Proof Δ (Frozen.Shadow.covers w ctx kids zs)) :
    Saved Δ gate N p (Exit.dst N s g) (Ledger.insert N s g ctx xs a book)
      (Links.add N s g f ctx pc w xs l a refs log) (snoc vault kids) (snoc shelf zs) :=
  (old.draw (index s g) (.numeral 2)).pushRow (acceptProof _ _ _ _ _ _ _ _ _ _ ok)
    (Archive.freeze g rows) links nums (Cert.relocate (captureLink _ _ _) certs) marks

def Saved.trigger (ok : Proof Δ (guarded gate w
    (item (size log) f j v pc .zero w u .zero .zero .zero .zero))) :
    Saved Δ gate N p s (snoc book (Ledger.entry u .zero .zero .zero))
      (insert log f j v pc w u .zero .zero .zero .zero) (snoc vault .zero) (snoc shelf .zero) :=
  old.pushRow (acceptSpecial ok) (Inputs.initial _ _) (Inputs.initial _ _)
    (Frozen.initial _) (Inputs.initial _ _) (Inputs.initial _ _)
end Mixed
end Special
end Vault
end Cert

end TreeScan.Travel.Inputs.Archive.Links

end TimeTravelZF.Aux.Replay.Numeric.Internal
