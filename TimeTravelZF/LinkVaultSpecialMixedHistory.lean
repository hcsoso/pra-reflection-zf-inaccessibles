import TimeTravelZF.LinkVaultSpecialMixedStore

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
/-- A joint archive. Every check uses the same log index. -/
structure Saved (Δ : List (Formula n)) (gate : Program 1) (N p s book log vault shelf : Term n) where
  rows : Proof Δ (Ledger.valid N p s book)
  linked : Proof Δ (History.consistent book log)
  checked : Proof Δ (sites gate log)
  numerical : Proof Δ (Frozen.saved log)
  physical : Proof Δ (Vault.valid N p s log vault)
  labels : Proof Δ (Frozen.Shadow.Storage.valid log vault shelf)

def empty (gate : Program 1) (N p s : Term n) : Saved Δ gate N p s .zero .zero .zero .zero :=
  ⟨Entries.nil _ _,History.empty,Entries.nil _ _,Entries.nil _ _,Vault.empty _ _ _,Frozen.Shadow.Storage.empty⟩

variable (old : Saved Δ gate N p s book log vault shelf)
include old

def Saved.draw (x k : Term n) :
    Saved Δ gate N p (Birth.output N s x k) book log vault shelf :=
  ⟨Ledger.draw _ _ old.rows,old.linked,old.checked,old.numerical,Vault.draw _ _ old.physical,old.labels⟩

def Saved.trip (a d u v j z : Term n) :
    Saved Δ gate N p (result s a d u v j z) book log vault shelf :=
  ⟨Ledger.trip _ _ _ _ _ _ old.rows,old.linked,old.checked,old.numerical,
    Vault.trip _ _ _ _ _ _ old.physical,old.labels⟩

def Saved.pushRow (ok : Proof Δ (Entries.valid (inspect gate) .zero (item (size log) f j v pc l w u ctx xs a refs)))
    (rows : Proof Δ (Archive.frozen N p s u ctx xs a))
    (links : Proof Δ (availableNow log ctx a refs))
    (nums : Proof Δ (Frozen.live w ctx a refs))
    (certs : Proof Δ (Cert.covers (world N p (view s u)) (scope log) ctx xs kids))
    (marks : Proof Δ (Frozen.Shadow.covers w ctx kids zs)) :
    Saved Δ gate N p s (snoc book (Ledger.entry u ctx xs a))
      (snoc log (item (size log) f j v pc l w u ctx xs a refs))
      (snoc vault kids) (snoc shelf zs) :=
  ⟨Entries.append old.rows (Ledger.encode rows),History.store _ _ _ _ old.linked links,
    Entries.append old.checked ok,Entries.append old.numerical (saveNumerical _ _ _ _ _ _ _ _ nums),
    savePhysical _ _ _ _ _ _ _ _ old.physical certs,saveLabels _ _ _ _ _ _ _ _ _ old.labels marks⟩
end Mixed
end Special
end Vault
end Cert

end TreeScan.Travel.Inputs.Archive.Links

end TimeTravelZF.Aux.Replay.Numeric.Internal
